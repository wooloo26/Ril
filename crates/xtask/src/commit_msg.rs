use std::{env, fs};

const SCISSORS_LINE: &str = "# ------------------------ >8 ------------------------";

/// Validates a Git commit message against repository rules:
/// uppercase ASCII first non-blank line, and no colons (`:`).
pub(crate) fn validate(raw: &str, strip_comments: bool) -> Result<(), &'static str> {
    let mut saw_first = false;
    for line in raw.lines() {
        if strip_comments && line.starts_with(SCISSORS_LINE) {
            break;
        }
        if strip_comments && line.starts_with('#') {
            continue;
        }
        let cleaned = line.trim_end();
        if !saw_first && cleaned.is_empty() {
            continue;
        }
        if !saw_first
            && !cleaned
                .bytes()
                .next()
                .is_some_and(|b| b.is_ascii_uppercase())
        {
            return Err("Start the commit message with an uppercase ASCII letter.");
        }
        if cleaned.contains(':') {
            return Err("Remove colons (:) from the commit message.");
        }
        saw_first = true;
    }
    if !saw_first {
        return Err("Start the commit message with an uppercase ASCII letter.");
    }
    Ok(())
}

pub(crate) fn run(args: &[String]) -> u8 {
    let Some(path) = args.first() else {
        eprintln!("Usage: xtask commit-msg <COMMIT_MSG_FILE>");
        return 2;
    };
    if path == "-h" || path == "--help" {
        println!("Usage: xtask commit-msg <COMMIT_MSG_FILE>");
        return 0;
    }
    let text = match fs::read_to_string(path) {
        Ok(s) => s,
        Err(err) => {
            eprintln!("commit-msg: {err}");
            return 2;
        }
    };
    let strip_comments = env::var("GIT_EDITOR").ok().as_deref() != Some(":");
    match validate(&text, strip_comments) {
        Ok(()) => 0,
        Err(msg) => {
            eprintln!("{msg}");
            1
        }
    }
}

#[cfg(test)]
mod tests {
    use super::validate;

    #[test]
    fn accepts_uppercase_without_colons() {
        assert_eq!(
            validate("Add unified typed lexer\n\nDetails without colons.\n", true),
            Ok(())
        );
    }

    #[test]
    fn rejects_lowercase_and_empty_and_colons() {
        assert!(validate("add lowercase subject", true).is_err());
        assert!(validate("   \n# comment only\n", true).is_err());
        assert!(validate("Feat: colon in subject", true).is_err());
        assert!(validate("Valid subject\n\nBody: colon", true).is_err());
    }

    #[test]
    fn ignores_git_comments_and_scissors_when_stripping() {
        let msg = "# comment: ignored\n\nValid subject\n# ------------------------ >8 ------------------------\nDiff: ignored\n";
        assert_eq!(validate(msg, true), Ok(()));
        assert!(validate("# comment", false).is_err());
    }
}
