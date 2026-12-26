$( tests/elaborator/is-and-verb-phrases/not-small-is-is-not-small, elaborated from tests/elaborator/is-and-verb-phrases.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.elaborator.is-and-verb-phrases.not-small-is-is-not-small $p |- ( ( A e. RR /\ -. ( -u 1 < A /\ A < 1 ) ) -> -. ( -u 1 < A /\ A < 1 ) ) $=
    ( cr wcel c1 cneg clt wbr wa wn simpr ) ABCDEAFGADFGHIJ $.
$}
