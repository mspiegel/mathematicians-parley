//! Splitting a sentence into tokens.

use std::iter;

use indexmap::IndexSet;
use unicode_properties::{GeneralCategory, UnicodeGeneralCategory};

use super::symbol::Symbol;
use crate::outcome::{Checked, Problem};
use crate::text::repr;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TokenKind {
    Word,
    Name,
    Numeral,
    /// A numeral written raised, the exponent of `x²` or `2¹⁰`. Its text
    /// is the digits as written raised.
    Raised,
    Symbol,
    Open,
    Close,
}

/// What a text may write as a name. The page writes letters; a record's
/// `condition` also writes its holes, `_1`, `_2`, … (`DATABASE.md`), which
/// no page may write.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Lexing {
    Page,
    Holes,
}

#[derive(Clone, Debug)]
pub struct Token {
    pub kind: TokenKind,
    /// Interned: a text writes few distinct tokens, and the tokens of every
    /// formula of the corpus are held at once, millions of them, each of a
    /// character or a few.
    pub text: Symbol,
    /// Where it starts, counted in characters.
    pub at: usize,
}

/// A letter as a name or a word is spelt with: Latin, or Greek.
pub fn is_letter(c: char) -> bool {
    c.is_ascii_alphabetic() || ('α'..='ω').contains(&c) || ('Α'..='Ω').contains(&c)
}

/// What may follow a name's letter: a subscript digit, or a prime.
pub fn is_mark(c: char) -> bool {
    ('₀'..='₉').contains(&c) || c == '′'
}

/// The raised digits ⁰ to ⁹, in order of their value.
pub const RAISED: [char; 10] = ['⁰', '¹', '²', '³', '⁴', '⁵', '⁶', '⁷', '⁸', '⁹'];

/// The raised characters other than digits, each with the character it
/// raises: the letters Unicode raises, Latin and Greek, and the signs and
/// brackets an exponent is written with. q and the capitals C, F, Q, S, X,
/// Y and Z have no raised form, so an exponent writing one is written with
/// `^` (`GRAMMAR.md`, Tokens).
pub const RAISED_OTHERS: [(char, char); 57] = [
    ('ᵃ', 'a'),
    ('ᵇ', 'b'),
    ('ᶜ', 'c'),
    ('ᵈ', 'd'),
    ('ᵉ', 'e'),
    ('ᶠ', 'f'),
    ('ᵍ', 'g'),
    ('ʰ', 'h'),
    ('ⁱ', 'i'),
    ('ʲ', 'j'),
    ('ᵏ', 'k'),
    ('ˡ', 'l'),
    ('ᵐ', 'm'),
    ('ⁿ', 'n'),
    ('ᵒ', 'o'),
    ('ᵖ', 'p'),
    ('ʳ', 'r'),
    ('ˢ', 's'),
    ('ᵗ', 't'),
    ('ᵘ', 'u'),
    ('ᵛ', 'v'),
    ('ʷ', 'w'),
    ('ˣ', 'x'),
    ('ʸ', 'y'),
    ('ᶻ', 'z'),
    ('ᴬ', 'A'),
    ('ᴮ', 'B'),
    ('ᴰ', 'D'),
    ('ᴱ', 'E'),
    ('ᴳ', 'G'),
    ('ᴴ', 'H'),
    ('ᴵ', 'I'),
    ('ᴶ', 'J'),
    ('ᴷ', 'K'),
    ('ᴸ', 'L'),
    ('ᴹ', 'M'),
    ('ᴺ', 'N'),
    ('ᴼ', 'O'),
    ('ᴾ', 'P'),
    ('ᴿ', 'R'),
    ('ᵀ', 'T'),
    ('ᵁ', 'U'),
    ('ⱽ', 'V'),
    ('ᵂ', 'W'),
    ('ᵅ', 'α'),
    ('ᵝ', 'β'),
    ('ᵞ', 'γ'),
    ('ᵟ', 'δ'),
    ('ᵋ', 'ε'),
    ('ᶿ', 'θ'),
    ('ᶥ', 'ι'),
    ('ᶲ', 'φ'),
    ('ᵡ', 'χ'),
    ('⁺', '+'),
    ('⁻', '−'),
    ('⁽', '('),
    ('⁾', ')'),
];

/// The character a raised character raises, or None for any other.
fn raised_other(c: char) -> Option<char> {
    RAISED_OTHERS
        .iter()
        .find(|(raised, _)| *raised == c)
        .map(|(_, plain)| *plain)
}

/// A run of raised characters written plainly, `ᵏ⁺¹` as `k+1`; None where
/// some character is not raised.
pub fn lowered_run(run: &str) -> Option<String> {
    run.chars()
        .map(|c| raised_digit(c).or_else(|| raised_other(c)))
        .collect()
}

/// A plain run written raised, `k` as `ᵏ`; None where some character has
/// no raised form, as q has none.
pub fn raised_run(plain: &str) -> Option<String> {
    plain
        .chars()
        .map(|c| match c.to_digit(10) {
            Some(d) => Some(RAISED[d as usize]),
            None => RAISED_OTHERS
                .iter()
                .find(|(_, p)| *p == c)
                .map(|(raised, _)| *raised),
        })
        .collect()
}

/// A raised character of either kind: a digit, or one of the others.
pub fn is_raised(c: char) -> bool {
    raised_digit(c).is_some() || raised_other(c).is_some()
}

/// The roots Unicode writes as one character, each with its index raised.
const ONE_CHARACTER_ROOTS: [(char, char); 2] = [('∛', '³'), ('∜', '⁴')];

/// The value a raised digit writes, or None for any other character.
pub fn raised_digit(c: char) -> Option<char> {
    let at = RAISED.iter().position(|r| *r == c)?;
    char::from_digit(at as u32, 10)
}

/// A numeral written in raised digits, `¹⁰` for 10.
pub fn raised(numeral: &str) -> String {
    numeral
        .chars()
        .map(|c| c.to_digit(10).map_or(c, |d| RAISED[d as usize]))
        .collect()
}

/// The numeral a run of raised digits writes, `10` for `¹⁰`.
pub fn lowered(run: &str) -> String {
    run.chars().map(|c| raised_digit(c).unwrap_or(c)).collect()
}

/// A decimal digit, as `\d` reads one: any character that is a digit in
/// some script.
pub fn is_digit(c: char) -> bool {
    c.general_category() == GeneralCategory::DecimalNumber
}

/// Whether a run of raised characters is made of the symbols patterns
/// write, one after another. A digit goes on with the numeral before it, so
/// `⁻¹⁰` is an exponent and not the symbol `⁻¹` with a 0 after it.
fn all_symbols(run: &str, raised_symbols: &IndexSet<String>) -> bool {
    if run.is_empty() {
        return true;
    }
    let opens_with_digit = |rest: &str| {
        rest.chars()
            .next()
            .is_some_and(|c| raised_digit(c).is_some())
    };
    raised_symbols.iter().any(|symbol| {
        run.strip_prefix(symbol.as_str()).is_some_and(|rest| {
            !opens_with_digit(rest) && all_symbols(rest, raised_symbols)
        })
    })
}

/// What a line is cut into tokens by, read from the records before any proof.
#[derive(Clone, Debug)]
pub struct Vocabulary {
    /// The words the notations' patterns write.
    pub words: IndexSet<String>,
    /// The library functions' names of two letters or more, each read as one
    /// name where it would otherwise be read one letter at a time.
    pub long_names: IndexSet<String>,
    /// The patterns' symbols, longest first.
    pub symbols: Vec<String>,
    /// Each run of raised characters a pattern writes, `⁻¹` of `_⁻¹`: a run
    /// on the page that is not made of these is an exponent.
    pub raised_symbols: IndexSet<String>,
}

/// A run of letters is a declared word if one matches by longest match, a
/// library function's name of several letters if one of those matches
/// further, and otherwise a single name. A numeral is a maximal run of
/// digits. Round brackets belong to the grammar rather than to any notation.
///
/// The words come from the notation records and the long names from the
/// library's definitions, both read before any proof, so how a line lexes
/// never depends on what a proof defines.
///
/// The position is carried because text that does not lex is a defect with
/// somewhere to point, and a defect with nowhere to point reads like a route
/// declining.
///
/// At the start of a sentence a declared word also matches with its first
/// letter capitalised, which is how the corpus writes `For all` and `There
/// is`. The allowance is deliberately that narrow: matching case anywhere
/// would let the name `s` match the declared word `S`.
pub fn tokenise(
    text: &str,
    vocabulary: &Vocabulary,
    lexing: Lexing,
    path: &str,
    line: usize,
) -> Checked<Vec<Token>> {
    let Vocabulary {
        words,
        long_names,
        symbols,
        raised_symbols,
    } = vocabulary;
    let chars: Vec<char> = text.chars().collect();
    // Where each character starts in `text`, and its end: a token's text is
    // the slice between two of them, interned without a copy.
    let starts: Vec<usize> = text
        .char_indices()
        .map(|(at, _)| at)
        .chain(iter::once(text.len()))
        .collect();
    let piece = |from: usize, to: usize| &text[starts[from]..starts[to]];
    let mut out: Vec<Token> = Vec::new();
    let mut i = 0;
    let take = |out: &mut Vec<Token>, kind, spelling: &str, at: usize| -> usize {
        let len = spelling.chars().count();
        out.push(Token {
            kind,
            text: Symbol::of(spelling),
            at,
        });
        at + len
    };
    while i < chars.len() {
        let c = chars[i];
        if c.is_whitespace() {
            while i < chars.len() && chars[i].is_whitespace() {
                i += 1;
            }
            continue;
        }
        if lexing == Lexing::Holes
            && c == '_'
            && chars.get(i + 1).is_some_and(char::is_ascii_digit)
        {
            let end = (i + 1..chars.len())
                .find(|&j| !chars[j].is_ascii_digit())
                .unwrap_or(chars.len());
            i = take(&mut out, TokenKind::Name, piece(i, end), i);
            continue;
        }
        // A size of the matrix in a hole, `@rows1`, which a condition asks
        // an index to be within (`targets::shape_part`).
        if lexing == Lexing::Holes
            && c == '@'
            && chars.get(i + 1).is_some_and(char::is_ascii_lowercase)
        {
            let end = (i + 1..chars.len())
                .find(|&j| !chars[j].is_ascii_alphanumeric())
                .unwrap_or(chars.len());
            i = take(&mut out, TokenKind::Name, piece(i, end), i);
            continue;
        }
        if c == '(' || c == ')' {
            let kind = if c == '(' {
                TokenKind::Open
            } else {
                TokenKind::Close
            };
            i = take(&mut out, kind, piece(i, i + 1), i);
            continue;
        }
        if is_digit(c) {
            let end = (i..chars.len())
                .find(|&j| !is_digit(chars[j]))
                .unwrap_or(chars.len());
            i = take(&mut out, TokenKind::Numeral, piece(i, end), i);
            continue;
        }
        // ∛ and ∜ are ³√ and ⁴√ written as one character, as Unicode
        // gives them: the root's index and its sign, both at that character.
        if let Some(index) = ONE_CHARACTER_ROOTS
            .iter()
            .find(|(root, _)| *root == c)
            .map(|(_, index)| *index)
        {
            out.push(Token {
                kind: TokenKind::Raised,
                text: Symbol::of(&index.to_string()),
                at: i,
            });
            out.push(Token {
                kind: TokenKind::Symbol,
                text: Symbol::of("√"),
                at: i,
            });
            i += 1;
            continue;
        }
        // A run of raised digits is one numeral, written raised: the
        // exponent of a power the page writes as `x²`. A run writing
        // anything else is the exponent it spells lowered, and is read as
        // that exponent written with `^`: `aᵏ⁺¹` is `a^(k+1)`, one tree with
        // it, and `f⁽ⁿ⁾` is `f^(n)`, which the stem's sort reads as a power
        // or an n-th derivative. A notation's symbol that opens with a
        // raised character is that symbol, `a⁻¹` an inverse and `Aᵀ` a
        // transpose, and never an exponent: the run is one such symbol or
        // several, `Aᵀ⁻¹` the inverse of a transpose, and `a⁻ᵐ` and `a⁻²`
        // are a to the −m and to the −2.
        let declared = || {
            raised_other(c).is_some() && {
                let run: String =
                    chars[i..].iter().take_while(|&&r| is_raised(r)).collect();
                all_symbols(&run, raised_symbols)
            }
        };
        if is_raised(c) && !declared() {
            let end = (i..chars.len())
                .find(|&j| !is_raised(chars[j]))
                .unwrap_or(chars.len());
            let run = &chars[i..end];
            if run.iter().all(|&r| raised_digit(r).is_some()) {
                i = take(&mut out, TokenKind::Raised, piece(i, end), i);
                continue;
            }
            let plain: String = run
                .iter()
                .map(|&r| raised_digit(r).or_else(|| raised_other(r)).unwrap_or(r))
                .collect();
            let inner = tokenise(&plain, vocabulary, lexing, path, line)?;
            let bracketed = run.first() == Some(&'⁽') && closes_at_end(run);
            let at = |kind, text: &str| Token {
                kind,
                text: Symbol::of(text),
                at: i,
            };
            out.push(at(TokenKind::Symbol, "^"));
            if !bracketed {
                out.push(at(TokenKind::Open, "("));
            }
            out.extend(inner.into_iter().map(|t| Token { at: i, ..t }));
            if !bracketed {
                out.push(at(TokenKind::Close, ")"));
            }
            i = end;
            continue;
        }
        if is_letter(c) {
            let end = (i..chars.len())
                .find(|&j| !is_letter(chars[j]))
                .unwrap_or(chars.len());
            let run = piece(i, end);
            let lowered: Option<String> =
                (out.is_empty() && c.is_uppercase()).then(|| {
                    c.to_lowercase()
                        .chain(chars[i + 1..end].iter().copied())
                        .collect()
                });
            let candidates = iter::once(run).chain(lowered.as_deref());
            // Only a word of two letters or more is lexed as a word. One
            // declared literal is a single letter, `a` in "form a triangle"
            // and in "there is a bijection", and it is also one of the
            // commonest variable names. A single letter is therefore always a
            // name, and a pattern's single-letter literal still matches it,
            // because a pattern matches a token by its text.
            let hit = candidates
                .into_iter()
                .find_map(|cand| longest_prefix_in(cand, words));
            // A library function's name is read as written, never lowered at
            // the start of a sentence, since a name keeps its case everywhere.
            let name = longest_prefix_in(run, long_names);
            let letters = |s: Option<&str>| s.map_or(0, |s| s.chars().count());
            if let Some(name) = name.filter(|_| letters(name) > letters(hit)) {
                i = take(&mut out, TokenKind::Name, name, i);
                continue;
            }
            if let Some(word) = hit {
                i = take(&mut out, TokenKind::Word, word, i);
                continue;
            }
            let mut end = i + 1;
            while end < chars.len() && is_mark(chars[end]) {
                end += 1;
            }
            i = take(&mut out, TokenKind::Name, piece(i, end), i);
            continue;
        }
        let rest = &text[starts[i]..];
        if let Some(sym) = symbols.iter().find(|s| rest.starts_with(s.as_str())) {
            i = take(&mut out, TokenKind::Symbol, sym, i);
            continue;
        }
        let near: String = chars[i..(i + 12).min(chars.len())].iter().collect();
        return Err(Problem::new(
            path,
            line,
            format!("no token at {} in {}", repr(&near), repr(text)),
        ));
    }
    Ok(out)
}

/// Whether the raised bracket opening `run` closes at its last character,
/// so the run is one bracketed exponent, `⁽ⁿ⁺¹⁾`, and not two, `⁽ᵃ⁾⁽ᵇ⁾`.
fn closes_at_end(run: &[char]) -> bool {
    let mut depth = 0usize;
    for (at, &c) in run.iter().enumerate() {
        match c {
            '⁽' => depth += 1,
            '⁾' => {
                depth = depth.saturating_sub(1);
                if depth == 0 {
                    return at + 1 == run.len();
                }
            }
            _ => {}
        }
    }
    false
}

/// The longest start of `run`, two letters or more, that `set` holds.
fn longest_prefix_in<'r>(run: &'r str, set: &IndexSet<String>) -> Option<&'r str> {
    run.char_indices()
        .rev()
        .take_while(|&(at, _)| at > 0)
        .map(|(at, c)| &run[..at + c.len_utf8()])
        .find(|prefix| set.contains(*prefix))
}
