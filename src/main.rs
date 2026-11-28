use std::env;
use std::fs;
use std::process;

use ochevidnost::elaborate::Elaborator;
use ochevidnost::morph::MorphAnalyzer;
use ochevidnost::parser::Parser;

fn usage() -> ! {
    eprintln!(
        "Usage:\n  ochevidnost morph <word...>\n  ochevidnost parse <file.och>\n  ochevidnost elaborate <file.och> [-o <Out.lean>]"
    );
    process::exit(2);
}

fn main() {
    let args: Vec<String> = env::args().skip(1).collect();
    if args.is_empty() {
        usage();
    }

    match args[0].as_str() {
        "morph" => {
            if args.len() < 2 {
                usage();
            }
            let m = MorphAnalyzer::new();
            for w in &args[1..] {
                println!("{w}:");
                for r in m.analyze(w) {
                    println!(
                        "  lemma={} pos={:?} cases={:?} nums={:?} genders={:?}",
                        r.lemma, r.pos, r.agr.cases, r.agr.nums, r.agr.genders
                    );
                }
            }
        }
        "parse" => {
            if args.len() != 2 {
                usage();
            }
            let src = fs::read_to_string(&args[1]).unwrap_or_else(|e| {
                eprintln!("error reading {}: {e}", args[1]);
                process::exit(1);
            });
            let mut parser = Parser::new(&src).unwrap_or_else(|e| {
                eprintln!("lex error: {e}");
                process::exit(1);
            });
            let doc = parser.parse_document().unwrap_or_else(|e| {
                eprintln!("parse error: {e}");
                process::exit(1);
            });
            println!("Parsed {} top-level sections.", doc.items.len());
            println!("Learned notions ({}):", parser.env.notions.len());
            let mut keys: Vec<_> = parser.env.notions.keys().cloned().collect();
            keys.sort();
            for k in keys {
                println!("  - {k}: {:?}", parser.env.notions[&k].kind);
            }
            for (i, item) in doc.items.iter().enumerate() {
                println!("[{}] {:?}", i + 1, item);
            }
        }
        "elaborate" => {
            if args.len() != 2 && !(args.len() == 4 && args[2] == "-o") {
                usage();
            }
            let in_path = &args[1];
            let src = fs::read_to_string(in_path).unwrap_or_else(|e| {
                eprintln!("error reading {in_path}: {e}");
                process::exit(1);
            });
            let mut parser = Parser::new(&src).unwrap_or_else(|e| {
                eprintln!("{in_path}: lex error: {e}");
                process::exit(1);
            });
            let doc = parser.parse_document().unwrap_or_else(|e| {
                eprintln!("{in_path}: parse error: {e}");
                process::exit(1);
            });
            let mut elab = Elaborator::new(&parser.env);
            let res = elab
                .elaborate_document(&doc, &format!("Elaborated from `{in_path}` by ochevidnost"))
                .unwrap_or_else(|e| {
                    eprintln!("{in_path}: elaboration/refutation error:\n  {e}");
                    process::exit(1);
                });
            if args.len() == 4 {
                fs::write(&args[3], &res.lean_source).unwrap_or_else(|e| {
                    eprintln!("error writing {}: {e}", args[3]);
                    process::exit(1);
                });
                println!("Wrote {} bytes to {}", res.lean_source.len(), args[3]);
            } else {
                print!("{}", res.lean_source);
            }
        }
        _ => usage(),
    }
}
