//! What Lean proved, as lean4export writes it.
//!
//! lean4export writes a Lean environment as lines of JSON: each name, each
//! universe level and each expression numbered, and each declaration by the
//! numbers of its name, type and value (`format_ndjson.md` in its
//! repository). This reads the names, the expressions and the declarations,
//! and answers two questions of a declaration: which axioms it rests on, and
//! whether its statement subtracts or divides in a type that computes
//! otherwise than the page does.

use std::collections::BTreeSet;

use indexmap::IndexMap;
use serde_json::{from_str, Value};

/// An expression, by the numbers of its parts.
#[derive(Clone, Debug)]
pub enum Expr {
    Bvar,
    Sort,
    Const(usize),
    App {
        func: usize,
        arg: usize,
    },
    Binder {
        ty: usize,
        body: usize,
        /// Whether the binder is explicit, `(x : α)`, rather than implicit,
        /// strict implicit or an instance, which Lean's elaborator fills.
        explicit: bool,
    },
    Let {
        ty: usize,
        value: usize,
        body: usize,
    },
    Lit,
    Proj {
        inner: usize,
    },
    Mdata {
        inner: usize,
    },
}

/// A declaration: its kind, and the numbers of its type and value.
#[derive(Clone, Debug)]
pub struct Decl {
    pub kind: String,
    pub ty: usize,
    pub value: Option<usize>,
    /// The constants an inductive type's declaration makes besides itself.
    pub made: Vec<String>,
}

/// A declaration as its line writes it, before every name is read.
struct Read {
    kind: String,
    /// Its name's number; None for an inductive declaration, which holds
    /// the names of what it makes instead.
    name: Option<usize>,
    ty: usize,
    value: Option<usize>,
    /// What an inductive declaration makes.
    made: Vec<Made>,
}

/// A type, constructor or recursor an inductive declaration makes: the
/// numbers of its name and its type.
struct Made {
    name: usize,
    ty: usize,
}

/// An export, read.
#[derive(Default)]
pub struct Export {
    names: Vec<Option<String>>,
    exprs: Vec<Option<Expr>>,
    pub decls: IndexMap<String, Decl>,
}

fn at<T: Clone>(v: &mut Vec<Option<T>>, i: usize, x: T) {
    if v.len() <= i {
        v.resize(i + 1, None);
    }
    v[i] = Some(x);
}

fn num(v: &Value, key: &str) -> Option<usize> {
    v.get(key)?.as_u64().map(|n| n as usize)
}

impl Export {
    /// The lines lean4export wrote; a line that does not read is reported
    /// with its number.
    pub fn read(text: &str) -> Result<Export, String> {
        let mut out = Export::default();
        // The anonymous name.
        at(&mut out.names, 0, String::new());
        let mut decls: Vec<Read> = Vec::new();
        for (n, line) in text.lines().enumerate() {
            if line.is_empty() {
                continue;
            }
            let v: Value = from_str(line).map_err(|e| {
                format!("line {} of the export does not read: {e}", n + 1)
            })?;
            if let Some(id) = num(&v, "in") {
                let name = if let Some(s) = v.get("str") {
                    let pre = num(s, "pre").unwrap_or(0);
                    let part = s.get("str").and_then(Value::as_str).unwrap_or("");
                    out.join(pre, part)
                } else if let Some(s) = v.get("num") {
                    let pre = num(s, "pre").unwrap_or(0);
                    let i = s.get("i").and_then(Value::as_u64).unwrap_or(0);
                    out.join(pre, &i.to_string())
                } else {
                    String::new()
                };
                at(&mut out.names, id, name);
                continue;
            }
            if let Some(id) = num(&v, "ie") {
                let expr = if v.get("bvar").is_some() {
                    Expr::Bvar
                } else if v.get("sort").is_some() {
                    Expr::Sort
                } else if let Some(c) = v.get("const") {
                    Expr::Const(num(c, "name").unwrap_or(0))
                } else if let Some(a) = v.get("app") {
                    Expr::App {
                        func: num(a, "fn").unwrap_or(0),
                        arg: num(a, "arg").unwrap_or(0),
                    }
                } else if let Some(b) = v.get("lam").or_else(|| v.get("forallE")) {
                    Expr::Binder {
                        ty: num(b, "type").unwrap_or(0),
                        body: num(b, "body").unwrap_or(0),
                        explicit: b.get("binderInfo").and_then(Value::as_str)
                            == Some("default"),
                    }
                } else if let Some(l) = v.get("letE") {
                    Expr::Let {
                        ty: num(l, "type").unwrap_or(0),
                        value: num(l, "value").unwrap_or(0),
                        body: num(l, "body").unwrap_or(0),
                    }
                } else if let Some(p) = v.get("proj") {
                    Expr::Proj {
                        inner: num(p, "struct").unwrap_or(0),
                    }
                } else if let Some(m) = v.get("mdata") {
                    Expr::Mdata {
                        inner: num(m, "expr").unwrap_or(0),
                    }
                } else {
                    Expr::Lit
                };
                at(&mut out.exprs, id, expr);
                continue;
            }
            if num(&v, "il").is_some() || v.get("meta").is_some() {
                continue;
            }
            // A declaration: one key, its kind.
            let Some((kind, body)) = v.as_object().and_then(|o| o.iter().next()) else {
                continue;
            };
            let made: Vec<Made> = match kind.as_str() {
                "inductive" => {
                    let names = |key: &str| -> Vec<Made> {
                        body.get(key)
                            .and_then(Value::as_array)
                            .map(|all| {
                                all.iter()
                                    .filter_map(|x| {
                                        Some(Made {
                                            name: num(x, "name")?,
                                            ty: num(x, "type").unwrap_or(0),
                                        })
                                    })
                                    .collect()
                            })
                            .unwrap_or_default()
                    };
                    let mut all = names("types");
                    all.extend(names("ctors"));
                    all.extend(names("recs"));
                    all
                }
                _ => Vec::new(),
            };
            let (Some(name), Some(ty)) = (num(body, "name"), num(body, "type")) else {
                // An inductive declaration holds its types inside it.
                if kind == "inductive" {
                    decls.push(Read {
                        kind: kind.clone(),
                        name: None,
                        ty: 0,
                        value: None,
                        made,
                    });
                }
                continue;
            };
            decls.push(Read {
                kind: kind.clone(),
                name: Some(name),
                ty,
                value: num(body, "value"),
                made,
            });
        }
        for Read {
            kind,
            name,
            ty,
            value,
            made,
        } in decls
        {
            let Some(name) = name else {
                // Each type, constructor and recursor of an inductive is a
                // constant an expression may name, with its own type, and
                // none is an axiom.
                for m in &made {
                    out.decls.insert(
                        out.name(m.name),
                        Decl {
                            kind: kind.clone(),
                            ty: m.ty,
                            value: None,
                            made: Vec::new(),
                        },
                    );
                }
                continue;
            };
            let made: Vec<String> = made.iter().map(|m| out.name(m.name)).collect();
            out.decls.insert(
                out.name(name),
                Decl {
                    kind,
                    ty,
                    value,
                    made,
                },
            );
        }
        Ok(out)
    }

    fn join(&self, pre: usize, part: &str) -> String {
        let before = self.name(pre);
        if before.is_empty() {
            part.to_string()
        } else {
            format!("{before}.{part}")
        }
    }

    /// The name numbered `id`.
    pub fn name(&self, id: usize) -> String {
        self.names.get(id).cloned().flatten().unwrap_or_default()
    }

    fn expr(&self, id: usize) -> Option<&Expr> {
        self.exprs.get(id).and_then(Option::as_ref)
    }

    /// The constants an expression names.
    fn constants(&self, root: usize, out: &mut BTreeSet<String>) {
        let mut stack = vec![root];
        let mut seen = BTreeSet::new();
        while let Some(id) = stack.pop() {
            if !seen.insert(id) {
                continue;
            }
            match self.expr(id) {
                Some(Expr::Const(n)) => {
                    out.insert(self.name(*n));
                }
                Some(Expr::App { func, arg }) => stack.extend([*func, *arg]),
                Some(Expr::Binder { ty, body, .. }) => stack.extend([*ty, *body]),
                Some(Expr::Let { ty, value, body }) => {
                    stack.extend([*ty, *value, *body])
                }
                Some(Expr::Proj { inner } | Expr::Mdata { inner }) => {
                    stack.push(*inner)
                }
                _ => {}
            }
        }
    }

    /// Whether the export declares an axiom beyond Lean's own. It declares
    /// what the declarations asked for reach and nothing else, so where it
    /// declares none, none of them rests on one: `axioms` walks all that one
    /// declaration reaches, and is for saying which do where some may.
    pub fn declares_axioms(&self) -> bool {
        self.decls.iter().any(|(name, d)| {
            d.kind == "axiom" && !STANDARD_AXIOMS.contains(&name.as_str())
        })
    }

    /// Every axiom a declaration rests on, through the types and values of
    /// every constant it reaches.
    pub fn axioms(&self, decl: &str) -> BTreeSet<String> {
        let mut out = BTreeSet::new();
        let mut seen: BTreeSet<String> = BTreeSet::new();
        let mut stack = vec![decl.to_string()];
        while let Some(name) = stack.pop() {
            if !seen.insert(name.clone()) {
                continue;
            }
            let Some(d) = self.decls.get(&name) else {
                continue;
            };
            if d.kind == "axiom" {
                out.insert(name.clone());
            }
            let mut reached = BTreeSet::new();
            if d.kind != "inductive" {
                self.constants(d.ty, &mut reached);
            }
            if let Some(v) = d.value {
                self.constants(v, &mut reached);
            }
            stack.extend(reached.into_iter().filter(|r| !seen.contains(r)));
        }
        out
    }

    /// An application taken apart into its head and its arguments, in order.
    fn spine(&self, id: usize) -> Spine {
        let mut args = Vec::new();
        let mut at = id;
        loop {
            match self.expr(at) {
                Some(Expr::App { func, arg }) => {
                    args.push(*arg);
                    at = *func;
                }
                Some(Expr::Mdata { inner }) => at = *inner,
                Some(Expr::Const(n)) => {
                    args.reverse();
                    return Spine {
                        head: at,
                        constant: Some(self.name(*n)),
                        args,
                    };
                }
                _ => {
                    args.reverse();
                    return Spine {
                        head: at,
                        constant: None,
                        args,
                    };
                }
            }
        }
    }

    /// Each operation a declaration's statement does in a type that computes
    /// otherwise than the page does (`unfaithful`), said once.
    pub fn unfaithful(&self, decl: &str) -> BTreeSet<String> {
        let mut out = BTreeSet::new();
        let Some(d) = self.decls.get(decl) else {
            return out;
        };
        let mut stack = vec![d.ty];
        while let Some(id) = stack.pop() {
            match self.expr(id) {
                Some(Expr::App { .. }) => {
                    let Spine {
                        head,
                        constant,
                        args,
                    } = self.spine(id);
                    if let Some(op) = constant.as_deref().and_then(operation) {
                        let ty = args
                            .first()
                            .and_then(|t| self.spine(*t).constant)
                            .unwrap_or_default();
                        out.extend(unfaithful(op, &ty));
                    }
                    // A head that is no constant, the map of
                    // `(fun y => y + 1) x`, does arithmetic of its own.
                    let Some(constant) = constant else {
                        stack.push(head);
                        stack.extend(args);
                        continue;
                    };
                    // Only what the statement writes is its arithmetic: the
                    // explicit arguments. An implicit argument or an
                    // instance is Lean's elaborator saying a type again,
                    // `Classical.propDecidable (x < 1/2)` of a case split, or
                    // a matrix's index set {x // x ∈ Finset.Icc 1 (n - 1)}
                    // in each argument of `Matrix.det` that names it.
                    let explicit = self.explicit_arguments(&constant);
                    for (i, arg) in args.into_iter().enumerate() {
                        if explicit.get(i).copied().unwrap_or(true) {
                            stack.push(arg);
                        }
                    }
                }
                Some(Expr::Binder { ty, body, .. }) => stack.extend([*ty, *body]),
                Some(Expr::Let { ty, value, body }) => {
                    stack.extend([*ty, *value, *body])
                }
                Some(Expr::Proj { inner } | Expr::Mdata { inner }) => {
                    stack.push(*inner)
                }
                _ => {}
            }
        }
        out
    }

    /// Whether each argument `constant` takes is explicit, in order, read
    /// from the binders its type opens with; empty for a constant the
    /// export does not declare.
    fn explicit_arguments(&self, constant: &str) -> Vec<bool> {
        let mut out = Vec::new();
        let Some(d) = self.decls.get(constant) else {
            return out;
        };
        let mut at = d.ty;
        loop {
            match self.expr(at) {
                Some(Expr::Binder { body, explicit, .. }) => {
                    out.push(*explicit);
                    at = *body;
                }
                Some(Expr::Mdata { inner }) => at = *inner,
                _ => return out,
            }
        }
    }
}

/// An application taken apart (`Export::spine`).
struct Spine {
    /// The expression applied, past every application and metadata.
    head: usize,
    /// The constant the head is, where it is one.
    constant: Option<String>,
    /// The arguments it is applied to, in order.
    args: Vec<usize>,
}

/// The page's name for a Lean arithmetic operation, by its constant; None
/// for any other constant.
pub fn operation(constant: &str) -> Option<&'static str> {
    Some(match constant {
        "HAdd.hAdd" => "addition",
        "HSub.hSub" => "subtraction",
        "HMul.hMul" => "multiplication",
        "HDiv.hDiv" => "division",
        "HPow.hPow" => "power",
        "Neg.neg" => "negation",
        _ => return None,
    })
}

/// The axioms every Lean proof may rest on: those of Lean's own logic.
pub const STANDARD_AXIOMS: [&str; 3] = ["propext", "Classical.choice", "Quot.sound"];

/// Why an operation in a type is not the page's: subtraction and negation
/// in ℕ stop at 0, and division in ℕ or ℤ rounds down. None where the type
/// computes as the page does.
fn unfaithful(op: &str, ty: &str) -> Option<String> {
    match (op, ty) {
        ("subtraction" | "negation", "Nat") => {
            Some(format!("{op} in ℕ, where it stops at 0"))
        }
        ("division", "Nat" | "Int") => Some(format!(
            "division in {}, where it rounds down",
            if ty == "Nat" { "ℕ" } else { "ℤ" }
        )),
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// An export of `t : a - b`, the subtraction in the type `ty`, whose
    /// proof is the constant `proof`, an axiom.
    fn export_of(ty: &str, proof: &str) -> Export {
        let names = ["HSub", "hSub", ty, proof, "t"];
        let mut lines: Vec<String> = Vec::new();
        for (i, name) in names.iter().enumerate() {
            // `hSub` is written under `HSub`, and the rest stand alone.
            let pre = usize::from(i == 1);
            lines.push(format!(
                r#"{{"in":{},"str":{{"pre":{pre},"str":"{name}"}}}}"#,
                i + 1
            ));
        }
        for (i, name) in [2, 3, 4].iter().enumerate() {
            lines.push(format!(r#"{{"ie":{i},"const":{{"name":{name},"us":[]}}}}"#));
        }
        lines.push(r#"{"ie":3,"app":{"fn":0,"arg":1}}"#.to_string());
        lines.push(r#"{"axiom":{"name":4,"type":1}}"#.to_string());
        lines.push(r#"{"thm":{"name":5,"type":3,"value":2}}"#.to_string());
        Export::read(&lines.join("\n")).expect("the export reads")
    }

    #[test]
    fn a_subtraction_in_the_naturals_is_not_the_pages() {
        let said = export_of("Nat", "propext").unfaithful("t");
        assert_eq!(
            said.into_iter().collect::<Vec<_>>(),
            ["subtraction in ℕ, where it stops at 0"]
        );
        assert!(export_of("Rat", "propext").unfaithful("t").is_empty());
    }

    #[test]
    fn a_proof_left_as_sorry_declares_an_axiom() {
        let left = export_of("Rat", "sorryAx");
        assert!(left.declares_axioms());
        assert_eq!(left.axioms("t"), BTreeSet::from(["sorryAx".to_string()]));
        assert!(!export_of("Rat", "propext").declares_axioms());
    }
}
