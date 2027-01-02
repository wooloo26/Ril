import * as cp from "node:child_process";
import * as fs from "node:fs";
import * as os from "node:os";
import * as path from "node:path";
import * as vscode from "vscode";
import type {
  JsonRpcMessage,
  LspInitializeResult,
  LspPublishDiagnosticsParams,
  LspRange,
  LspSettings,
} from "./lspTypes.js";

const CLIENT_SEMANTIC_TOKEN_TYPES = [
  "namespace",
  "type",
  "typeParameter",
  "function",
  "parameter",
  "variable",
  "property",
  "enumMember",
  "macro",
  "keyword",
  "modifier",
  "comment",
  "string",
  "number",
  "operator",
] as const;

const CLIENT_SEMANTIC_TOKEN_MODIFIERS = [
  "declaration",
  "readonly",
  "modification",
  "defaultLibrary",
  "documentation",
  "panic",
  "abort",
  "diverge",
] as const;

function isStringArray(value: unknown): value is readonly string[] {
  return Array.isArray(value) && value.every((item) => typeof item === "string");
}

interface ServerCommand {
  readonly command: string;
  readonly args: readonly string[];
  readonly cwd?: string;
}

interface PendingRequest {
  readonly resolve: (value: unknown) => void;
  readonly reject: (err: Error) => void;
}

function isExecutable(filePath: string): boolean {
  try {
    fs.accessSync(filePath, fs.constants.X_OK);
    return fs.statSync(filePath).isFile();
  } catch {
    return false;
  }
}

function cargoBinDir(): string {
  const cargoHome = (process.env["CARGO_HOME"] ?? "").trim();
  return cargoHome ? path.join(cargoHome, "bin") : path.join(os.homedir(), ".cargo", "bin");
}

function resolveCargoBinary(): string {
  const ext = process.platform === "win32" ? ".exe" : "";
  const homeCargo = path.join(cargoBinDir(), `cargo${ext}`);
  if (isExecutable(homeCargo)) {
    return homeCargo;
  }
  return "cargo";
}

export function readSettings(): LspSettings {
  const cfg = vscode.workspace.getConfiguration("ril");
  return {
    dotToPipe: cfg.get<boolean>("completion.dotToPipe", true),
    autoImport: cfg.get<boolean>("completion.autoImport", true),
    inlayHints: cfg.get<boolean>("inlayHints.enable", true),
    lint: cfg.get<boolean>("lint.enable", true),
  };
}

function makeServerCommand(
  command: string,
  args: readonly string[],
  workspaceRoot: string | null
): ServerCommand {
  return workspaceRoot !== null
    ? { command, args, cwd: workspaceRoot }
    : { command, args };
}

function resolveServerCommand(workspaceRoot: string | null): ServerCommand {
  const cfg = vscode.workspace.getConfiguration("ril");
  const configured = (cfg.get<string>("serverPath") ?? "").trim();
  if (configured) {
    const args = cfg.get<string[]>("serverArgs");
    return makeServerCommand(
      configured,
      Array.isArray(args) ? args : ["lsp"],
      workspaceRoot
    );
  }

  const ext = process.platform === "win32" ? ".exe" : "";
  if (workspaceRoot !== null) {
    const targetDirEnv = (process.env["CARGO_TARGET_DIR"] ?? "").trim();
    const targetRoot = targetDirEnv
      ? path.isAbsolute(targetDirEnv)
        ? targetDirEnv
        : path.join(workspaceRoot, targetDirEnv)
      : path.join(workspaceRoot, "target");
    const candidates = [
      path.join(targetRoot, "debug", `ril${ext}`),
      path.join(targetRoot, "release", `ril${ext}`),
    ];
    for (const candidate of candidates) {
      if (isExecutable(candidate)) {
        return { command: candidate, args: ["lsp"], cwd: workspaceRoot };
      }
    }
    const stage0Root = path.join(workspaceRoot, "stage0");
    if (
      fs.existsSync(path.join(stage0Root, "Cargo.toml")) &&
      fs.existsSync(path.join(stage0Root, "crates", "lang-cli"))
    ) {
      return {
        command: resolveCargoBinary(),
        args: ["run", "--quiet", "-p", "lang-cli", "--bin", "ril", "--", "lsp"],
        cwd: stage0Root,
      };
    }
  }

  const homeBin = path.join(cargoBinDir(), `ril${ext}`);
  if (isExecutable(homeBin)) {
    return makeServerCommand(homeBin, ["lsp"], workspaceRoot);
  }

  return makeServerCommand("ril", ["lsp"], workspaceRoot);
}

export function toVscodeRange(range: LspRange): vscode.Range {
  return new vscode.Range(
    range.start.line,
    range.start.character,
    range.end.line,
    range.end.character
  );
}

export function toLspRange(range: vscode.Range): LspRange {
  return {
    start: { line: range.start.line, character: range.start.character },
    end: { line: range.end.line, character: range.end.character },
  };
}

export function toVscodeSeverity(severity?: number): vscode.DiagnosticSeverity {
  switch (severity) {
    case 1:
      return vscode.DiagnosticSeverity.Error;
    case 2:
      return vscode.DiagnosticSeverity.Warning;
    case 3:
      return vscode.DiagnosticSeverity.Information;
    case 4:
      return vscode.DiagnosticSeverity.Hint;
    default:
      return vscode.DiagnosticSeverity.Error;
  }
}

export function toLspSeverity(severity: vscode.DiagnosticSeverity): number {
  switch (severity) {
    case vscode.DiagnosticSeverity.Error:
      return 1;
    case vscode.DiagnosticSeverity.Warning:
      return 2;
    case vscode.DiagnosticSeverity.Information:
      return 3;
    case vscode.DiagnosticSeverity.Hint:
      return 4;
    default:
      return 1;
  }
}

export class LspClient {
  public proc: cp.ChildProcessWithoutNullStreams | null = null;
  public ready: Promise<void> | null = null;
  public initialized = false;
  public disposed = false;
  public semanticTokensLegend: vscode.SemanticTokensLegend | null = null;

  private readonly workspaceRoot: string | null;
  private readonly out: vscode.OutputChannel;
  private readonly diagnostics: vscode.DiagnosticCollection;
  private buffer: Buffer = Buffer.alloc(0);
  private nextId = 1;
  private readonly pending = new Map<number, PendingRequest>();

  constructor(
    workspaceRoot: string | null,
    out: vscode.OutputChannel,
    diagnostics: vscode.DiagnosticCollection
  ) {
    this.workspaceRoot = workspaceRoot;
    this.out = out;
    this.diagnostics = diagnostics;
  }

  async start(): Promise<void> {
    const spec = resolveServerCommand(this.workspaceRoot);
    this.out.appendLine(
      `[lsp] starting: ${spec.command} ${spec.args.join(" ")} (cwd=${spec.cwd ?? "<none>"})`
    );

    const env: NodeJS.ProcessEnv = { ...process.env };
    const cargoBin = cargoBinDir();
    const currentPath = env["PATH"] ?? "";
    if (fs.existsSync(cargoBin) && !currentPath.includes(cargoBin)) {
      env["PATH"] = `${cargoBin}${path.delimiter}${currentPath}`;
    }

    const spawnOpts: cp.SpawnOptionsWithoutStdio =
      spec.cwd !== undefined
        ? { cwd: spec.cwd, env, stdio: ["pipe", "pipe", "pipe"] }
        : { env, stdio: ["pipe", "pipe", "pipe"] };

    const child = cp.spawn(spec.command, spec.args, spawnOpts);
    this.proc = child;

    child.stdout.on("data", (chunk: Buffer) => this.onData(chunk));
    child.stderr.on("data", (chunk: Buffer) => {
      this.out.append(chunk.toString("utf8"));
    });
    child.on("error", (err: Error) => {
      this.out.appendLine(`[lsp] process error: ${err.message}`);
      this.rejectAll(err);
    });
    child.on("exit", (code: number | null, signal: NodeJS.Signals | null) => {
      this.out.appendLine(`[lsp] exited (code=${String(code)}, signal=${String(signal)})`);
      this.rejectAll(new Error(`ril lsp exited (${String(code)})`));
      this.proc = null;
      this.initialized = false;
      this.semanticTokensLegend = null;
    });

    const rootUri =
      this.workspaceRoot !== null
        ? vscode.Uri.file(this.workspaceRoot).toString()
        : null;

    this.ready = this.request<LspInitializeResult | null>("initialize", {
      processId: process.pid,
      rootUri,
      initializationOptions: readSettings(),
      capabilities: {
        textDocument: {
          completion: {
            completionItem: { snippetSupport: true },
          },
          semanticTokens: {
            requests: { full: true },
            tokenTypes: CLIENT_SEMANTIC_TOKEN_TYPES,
            tokenModifiers: CLIENT_SEMANTIC_TOKEN_MODIFIERS,
            formats: ["relative"],
          },
        },
      },
    }).then((initResult) => {
      const legend = initResult?.capabilities?.semanticTokensProvider?.legend;
      if (
        legend &&
        isStringArray(legend.tokenTypes) &&
        isStringArray(legend.tokenModifiers)
      ) {
        this.semanticTokensLegend = new vscode.SemanticTokensLegend(
          [...legend.tokenTypes],
          [...legend.tokenModifiers]
        );
      }
      this.notify("initialized", {});
      this.initialized = true;
      for (const doc of vscode.workspace.textDocuments) {
        if (doc.languageId === "ril") {
          this.didOpen(doc);
        }
      }
    });

    await this.ready;
  }

  private rejectAll(err: Error): void {
    for (const entry of this.pending.values()) {
      entry.reject(err);
    }
    this.pending.clear();
  }

  private sendRaw(payload: unknown): boolean {
    if (!this.proc?.stdin.writable) {
      return false;
    }
    const body = Buffer.from(JSON.stringify(payload), "utf8");
    const header = Buffer.from(`Content-Length: ${String(body.length)}\r\n\r\n`, "ascii");
    this.proc.stdin.write(Buffer.concat([header, body]));
    return true;
  }

  request<T = unknown>(
    method: string,
    params: unknown,
    token?: vscode.CancellationToken
  ): Promise<T> {
    const id = this.nextId++;
    return new Promise<T>((resolve, reject) => {
      let cancelDisp: vscode.Disposable | undefined;
      const cleanup = () => {
        cancelDisp?.dispose();
        cancelDisp = undefined;
      };
      this.pending.set(id, {
        resolve: (value: unknown) => {
          cleanup();
          resolve(value as T);
        },
        reject: (err: Error) => {
          cleanup();
          reject(err);
        },
      });
      if (token) {
        if (token.isCancellationRequested) {
          this.pending.delete(id);
          reject(new Error("Request cancelled"));
          return;
        }
        cancelDisp = token.onCancellationRequested(() => {
          this.notify("$/cancelRequest", { id });
        });
      }
      const sent = this.sendRaw({ jsonrpc: "2.0", id, method, params });
      if (!sent) {
        this.pending.delete(id);
        cleanup();
        reject(new Error("ril lsp process is not running"));
      }
    });
  }

  notify(method: string, params: unknown): void {
    this.sendRaw({ jsonrpc: "2.0", method, params });
  }

  private onData(chunk: Buffer): void {
    this.buffer = Buffer.concat([this.buffer, chunk]);
    while (true) {
      const headerEnd = this.buffer.indexOf("\r\n\r\n");
      if (headerEnd === -1) {
        return;
      }
      const headerText = this.buffer.subarray(0, headerEnd).toString("ascii");
      const match = /Content-Length:\s*(\d+)/i.exec(headerText);
      const lengthStr = match?.[1];
      if (lengthStr === undefined) {
        this.buffer = this.buffer.subarray(headerEnd + 4);
        continue;
      }
      const length = Number.parseInt(lengthStr, 10);
      const total = headerEnd + 4 + length;
      if (this.buffer.length < total) {
        return;
      }
      const bodyText = this.buffer.subarray(headerEnd + 4, total).toString("utf8");
      this.buffer = this.buffer.subarray(total);
      let message: JsonRpcMessage;
      try {
        message = JSON.parse(bodyText) as JsonRpcMessage;
      } catch (err) {
        const msg = err instanceof Error ? err.message : String(err);
        this.out.appendLine(`[lsp] invalid JSON: ${msg}`);
        continue;
      }
      this.handleMessage(message);
    }
  }

  private handleMessage(message: JsonRpcMessage): void {
    if (message.id !== undefined) {
      const entry = this.pending.get(message.id);
      if (entry !== undefined) {
        this.pending.delete(message.id);
        if (message.error !== undefined) {
          entry.reject(new Error(message.error.message ?? "LSP request failed"));
        } else {
          entry.resolve(message.result);
        }
        return;
      }
    }

    if (message.method === "textDocument/publishDiagnostics" && message.params !== undefined) {
      const params = message.params as LspPublishDiagnosticsParams;
      const uri = vscode.Uri.parse(params.uri);
      const items = (params.diagnostics ?? []).map((d) => {
        const diag = new vscode.Diagnostic(
          toVscodeRange(d.range),
          d.message ?? "",
          toVscodeSeverity(d.severity)
        );
        if (d.code !== undefined && d.code !== null) {
          diag.code = d.code;
        }
        diag.source = d.source ?? "ril";
        if (Array.isArray(d.tags) && d.tags.length > 0) {
          const tags: vscode.DiagnosticTag[] = [];
          for (const t of d.tags) {
            if (t === 1) tags.push(vscode.DiagnosticTag.Unnecessary);
            if (t === 2) tags.push(vscode.DiagnosticTag.Deprecated);
          }
          if (tags.length > 0) {
            diag.tags = tags;
          }
        }
        if (Array.isArray(d.relatedInformation) && d.relatedInformation.length > 0) {
          diag.relatedInformation = d.relatedInformation.map(
            (info) =>
              new vscode.DiagnosticRelatedInformation(
                new vscode.Location(
                  vscode.Uri.parse(info.location.uri),
                  toVscodeRange(info.location.range)
                ),
                info.message
              )
          );
        }
        return diag;
      });
      this.diagnostics.set(uri, items);
    }
  }

  didOpen(doc: vscode.TextDocument): void {
    this.notify("textDocument/didOpen", {
      textDocument: {
        uri: doc.uri.toString(),
        languageId: "ril",
        version: doc.version,
        text: doc.getText(),
      },
    });
  }

  didChange(
    doc: vscode.TextDocument,
    changes?: readonly vscode.TextDocumentContentChangeEvent[]
  ): void {
    const contentChanges =
      changes && changes.length > 0
        ? changes.map((c) => ({
            range: toLspRange(c.range),
            text: c.text,
          }))
        : [{ text: doc.getText() }];
    this.notify("textDocument/didChange", {
      textDocument: {
        uri: doc.uri.toString(),
        version: doc.version,
      },
      contentChanges,
    });
  }

  didClose(doc: vscode.TextDocument): void {
    this.notify("textDocument/didClose", {
      textDocument: { uri: doc.uri.toString() },
    });
  }

  didChangeConfiguration(): void {
    this.notify("workspace/didChangeConfiguration", {
      settings: { ril: readSettings() },
    });
  }

  didChangeWatchedFiles(uri: vscode.Uri, type: 1 | 2 | 3): void {
    this.notify("workspace/didChangeWatchedFiles", {
      changes: [{ uri: uri.toString(), type }],
    });
  }

  async stop(): Promise<void> {
    this.disposed = true;
    this.initialized = false;
    this.semanticTokensLegend = null;
    if (!this.proc) {
      return;
    }
    try {
      await Promise.race([
        this.request("shutdown", null),
        new Promise<void>((resolve) => setTimeout(resolve, 1000)),
      ]);
      this.notify("exit", null);
    } catch {
      // Ignore shutdown errors on already-exited server.
    }
    if (this.proc) {
      this.proc.kill();
      this.proc = null;
    }
  }
}
