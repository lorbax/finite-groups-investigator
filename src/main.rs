use std::env;
use std::ffi::OsStr;
use std::process::{self, Command, Stdio};

const HELP: &str = "\
finite-groups <command>

  search                   Run the bounded GAP search and show the S3 witness
  lean-broken              Check the deliberately broken Lean proof
  lean-fixed               Check the repaired Lean proof and print its axiom dependencies
  literature [conjecture]  Ask Codex to find and compare sources for your conjecture";

const EXAMPLE_CONJECTURE: &str = "In an abelian group, if an element is conjugate to \
    its inverse, then its square is the identity.";

fn main() {
    let mut args = env::args_os().skip(1);
    let action = args.next();
    match (action.as_deref().and_then(OsStr::to_str), args.next()) {
        (Some("search"), None) => run("gap", &["-q", "-A", "-r", "--quitonbreak", "gap/search.g"]),
        (Some("lean-broken"), None) => run("lean", &["lean/Broken.lean"]),
        (Some("lean-fixed"), None) => run("lean", &["lean/Fixed.lean"]),
        (Some("literature"), conjecture) if args.next().is_none() => {
            let conjecture = conjecture.unwrap_or_else(|| EXAMPLE_CONJECTURE.into());
            let Some(conjecture) = conjecture.to_str().filter(|text| !text.trim().is_empty())
            else {
                eprintln!("Give the conjecture as one nonempty text argument.");
                process::exit(2);
            };
            let prompt = format!(
                "{}\nConjecture\n{conjecture}",
                include_str!("../literature/prompt.txt")
            );
            run(
                "codex",
                &[
                    "exec",
                    "--sandbox",
                    "read-only",
                    "--ephemeral",
                    "-c",
                    r#"web_search="live""#,
                    &prompt,
                ],
            );
        }
        (Some("-h" | "--help"), None) => println!("{HELP}"),
        _ => {
            eprintln!("{HELP}");
            process::exit(2);
        }
    }
}

fn run(program: &str, arguments: &[&str]) -> ! {
    match Command::new(program)
        .args(arguments)
        .current_dir(env!("CARGO_MANIFEST_DIR"))
        .stdin(Stdio::null())
        .status()
    {
        Ok(status) => process::exit(status.code().unwrap_or(1)),
        Err(error) => {
            eprintln!("Could not run {program} ({error})");
            process::exit(1);
        }
    }
}
