// @ril/runtime/devtools — Chrome/Node DevTools Custom Formatter for readable Ril values.
import { $isRilObj, K_ARR, K_BYTES, K_CLO, K_CTL, K_DRAFT, K_HANDLE, K_MAP, K_REC, K_STR, K_SUM, K_TUP, } from "./values.js";
export function installDevtoolsFormatter() {
    const g = globalThis;
    if (g.__rilDevtoolsInstalled)
        return;
    g.__rilDevtoolsInstalled = true;
    const formatter = {
        header(obj) {
            if (!$isRilObj(obj))
                return null;
            switch (obj.k) {
                case K_STR:
                    return ["span", { style: "color:#a5d6a7" }, JSON.stringify(obj.s)];
                case K_BYTES:
                    return ["span", { style: "color:#80cbc4" }, `bytes(${obj.b.length})`];
                case K_REC:
                    return ["span", { style: "color:#90caf9" }, `RilRecord{${obj.f.length}}`];
                case K_TUP:
                    return ["span", { style: "color:#ce93d8" }, `RilTuple(${obj.f.length})`];
                case K_ARR:
                    return ["span", { style: "color:#ffcc80" }, `RilArray[${obj.e.length}]`];
                case K_MAP:
                    return ["span", { style: "color:#ffab91" }, `RilMap[${obj.e.length}]`];
                case K_SUM:
                    return ["span", { style: "color:#f48fb1" }, `RilSum#${obj.tag}(${obj.f.length})`];
                case K_CLO:
                    return ["span", { style: "color:#b0bec5" }, "<Ril fn>"];
                case K_CTL:
                    return ["span", { style: "color:#b0bec5" }, `<Ril ctl consumed=${obj.consumed}>`];
                case K_HANDLE:
                    return ["span", { style: "color:#ffe082" }, "<Ffi::Handle>"];
                case K_DRAFT:
                    return ["span", { style: "color:#ef9a9a" }, "<Ril derive draft>"];
                default:
                    return null;
            }
        },
        hasBody(obj) {
            if (!$isRilObj(obj))
                return false;
            return (obj.k === K_REC ||
                obj.k === K_TUP ||
                obj.k === K_ARR ||
                obj.k === K_MAP ||
                (obj.k === K_SUM && obj.f.length > 0));
        },
        body(obj) {
            if (!$isRilObj(obj))
                return ["div", {}];
            if (obj.k === K_ARR) {
                return [
                    "ol",
                    { style: "list-style:none;padding-left:12px" },
                    ...obj.e.map((v, i) => ["li", {}, `${i}: `, ["object", { object: v }]]),
                ];
            }
            if (obj.k === K_MAP) {
                return [
                    "ol",
                    { style: "list-style:none;padding-left:12px" },
                    ...obj.e.map(([k, v]) => [
                        "li",
                        {},
                        ["object", { object: k }],
                        " => ",
                        ["object", { object: v }],
                    ]),
                ];
            }
            const items = obj.k === K_REC || obj.k === K_TUP || obj.k === K_SUM ? obj.f : [];
            return [
                "ol",
                { style: "list-style:none;padding-left:12px" },
                ...items.map((v, i) => ["li", {}, `${i}: `, ["object", { object: v }]]),
            ];
        },
    };
    if (!Array.isArray(g.devtoolsFormatters)) {
        g.devtoolsFormatters = [];
    }
    g.devtoolsFormatters.push(formatter);
}
//# sourceMappingURL=devtools.js.map
