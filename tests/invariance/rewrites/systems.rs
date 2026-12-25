//! A number system named by a define, and written by that name.

use super::*;

/// The files the rewrite reaches. A theorem that writes a number system is
/// written nearly everywhere in the corpus, and each file changed is built
/// again in both backends, so a few are chosen for what they write: a
/// membership of ℤ or ℕ said once, a term the statement says is whole, an
/// item over ℤ cited, a cast between systems, ℝ in analysis.
const NAMED_IN: &[&str] = &[
    "proofs/setmm/whole-number-by-size.proof",
    "proofs/setmm/size-is-natural.proof",
    "tests/elaborator/a-product-over-a-part-of-a-domain.proof",
    "tests/elaborator/a-congruence-chain-opening-with-an-equation.proof",
    "tests/elaborator/a-cited-conclusion-without-its-zero.proof",
    "tests/elaborator/a-cited-line-narrows-a-letter.proof",
    "tests/elaborator/a-calculation-asks-no-membership.proof",
    "tests/elaborator/a-define-read-over-another-letter.proof",
    "proofs/hammack/binomial-even-for-odd-k.proof",
    "proofs/hammack/central-binomial-even.proof",
    "proofs/hammack/irrational-between-rationals.proof",
    "proofs/wiedijk/bezout.proof",
    "proofs/wiedijk/am-gm.proof",
    "proofs/wiedijk/cauchy-schwarz.proof",
    "proofs/wiedijk/infinitely-many-primes.proof",
];

/// The number systems in the order one is chosen to be named, and what a
/// define naming each reads as.
const SYSTEMS_NAMED: [(&str, &str); 6] = [
    ("ℤ", "the integers"),
    ("ℕ", "the natural numbers"),
    ("ℝ", "the real numbers"),
    ("ℕ₀", "the natural numbers with 0"),
    ("ℚ", "the rational numbers"),
    ("ℂ", "the complex numbers"),
];

/// A number system a theorem writes, named in its header by a define, `let
/// W = ℤ`, and W written for it in every formula of the theorem. A defined
/// name is what it names (`SYNTAX.md`), so each theorem says what it said.
pub fn systems_named(ctx: &Context, path: &str, text: &str) -> Rewritten {
    named(ctx, path, text, 1)
}

/// As `systems_named`, the system named through a second name: `let V =
/// ℤ`, `let W = V`, and W written for it.
pub fn systems_named_twice(ctx: &Context, path: &str, text: &str) -> Rewritten {
    named(ctx, path, text, 2)
}

/// The system each theorem of the file writes first in `SYSTEMS_NAMED`'s
/// order, named by `levels` defines, each but the first naming the one
/// above it. A theorem another cites is left alone: its citers read its
/// statement as committed.
fn named(ctx: &Context, path: &str, text: &str, levels: usize) -> Rewritten {
    let mut lines: Vec<String> = text.lines().map(str::to_string).collect();
    let mut count = 0;
    let mut theorems = Vec::new();
    let mut declined = Vec::new();
    if !NAMED_IN.contains(&path) {
        return Rewritten {
            text: text.to_string(),
            lines: 0,
            theorems,
            declined,
        };
    }
    for (thm, end) in theorems_of(ctx, path, lines.len()) {
        if ctx.cited.contains(&thm.qualified()) {
            declined.push(Declined {
                theorem: thm.qualified(),
                why: "another theorem cites it".to_string(),
            });
            continue;
        }
        let lay = layout(thm, &lines, end);
        let Some((system, reads, places)) = SYSTEMS_NAMED
            .iter()
            .map(|(s, r)| (*s, *r, system_places(&lines, &lay, s)))
            .find(|(_, _, p)| !p.is_empty())
        else {
            continue;
        };
        let mut taken = match letters_used(ctx, &lines, &lay) {
            Ok(used) => used,
            Err(why) => {
                declined.push(Declined {
                    theorem: thm.qualified(),
                    why,
                });
                continue;
            }
        };
        let scope = &ctx.facts.corpus.scopes[thm.scope];
        for d in thm.defines.iter().chain(&scope.defines) {
            if let Some(name) = d.text.split_whitespace().next() {
                taken.insert(name.to_string());
            }
        }
        let mut names = Vec::new();
        for _ in 0..levels {
            let Some(name) = fresh_name(ctx, true, &taken) else {
                break;
            };
            taken.insert(name.clone());
            names.push(name);
        }
        if names.len() < levels {
            declined.push(Declined {
                theorem: thm.qualified(),
                why: "no capital letter is free to name the system".to_string(),
            });
            continue;
        }
        // Past every D label the theorem or its file declares: a block's
        // opener may take one, `direction` (D1), as a define does.
        let number = 1 + labels_owned(thm)
            .into_iter()
            .chain(
                scope
                    .defines
                    .iter()
                    .chain(&scope.phrases)
                    .map(|d| d.label.clone()),
            )
            .filter_map(|l| l.strip_prefix('D')?.parse::<usize>().ok())
            .max()
            .unwrap_or(0);
        let mut bases = label_bases(thm);
        let below = u32::try_from(number - 1).expect("a define's number fits");
        bases.entry("D".to_string()).or_insert(below);
        let last = names.last().expect("a name for each level");
        let mut changed: BTreeSet<usize> = BTreeSet::new();
        for (l, at) in places.into_iter().rev() {
            let mut c = chars(&lines[l]);
            let width = system.chars().count();
            c.splice(at..at + width, last.chars());
            lines[l] = c.into_iter().collect();
            changed.insert(l);
        }
        // The defines go in above the header's first line that writes a
        // formula, the first hypothesis or else the conclusion, so that
        // every line of the theorem is below them.
        let first = thm
            .hypotheses
            .first()
            .map_or(thm.conclusion_line, |h| h.line)
            - 1;
        let indent: String = lines[first]
            .chars()
            .take_while(|c| c.is_whitespace())
            .collect();
        let mut written = Vec::new();
        let mut labels = Vec::new();
        for (i, name) in names.iter().enumerate() {
            let value = match i {
                0 => system.to_string(),
                _ => names[i - 1].clone(),
            };
            let label = format!("D{}", number + i);
            let head = format!("{indent}let {name} = {value}");
            let pad = 70usize.saturating_sub(head.chars().count()).max(1);
            written.push(format!("{head}{}({label})", " ".repeat(pad)));
            let again = if i == 0 { "" } else { " again" };
            written.push(format!("{indent}    reads {reads}{again}"));
            labels.push(label);
        }
        let added = written.len();
        lines.splice(first..first, written);
        let mut owned = labels_owned(thm);
        owned.extend(labels);
        labels_counted(&mut lines[thm.line - 1..end + added], &owned, &bases);
        count += changed.len() + added;
        theorems.push(thm.qualified());
    }
    Rewritten {
        text: joined(lines, text),
        lines: count,
        theorems,
        declined,
    }
}

/// Where each formula of the theorem writes `system`, by line and the
/// character it starts at, in the order written. ℕ is not the start of ℕ₀.
fn system_places(lines: &[String], lay: &Layout, system: &str) -> Vec<(usize, usize)> {
    let mut out = Vec::new();
    let width = system.chars().count();
    for r in &lay.regions {
        let c = chars(&lines[r.line]);
        for at in r.from..r.to {
            let here = c[at..].starts_with(&chars(system));
            let longer = system == "ℕ" && c.get(at + width) == Some(&'₀');
            if here && !longer && at + width <= r.to {
                out.push((r.line, at));
            }
        }
    }
    out.sort();
    out.dedup();
    out
}
