$( tests/elaborator/primes-and-brackets/bracketed-formula, elaborated from tests/elaborator/primes-and-brackets.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  $d A x $.
  tests.elaborator.primes-and-brackets.bracketed-formula $p |- ( ( A e. RR /\ A. x e. RR x <_ A ) -> A <_ A ) $=
    ( cr wcel cv cle wbr wral wa simpr wi simpl id syl wceq breq1d rspcv mpd ) BCDZAEZBFGZACHZIZUBBBFGZSUBJUCSUBUDKUCSSSUBLSMNUAUDABCTBOZTBBFUEMPQNR $.
$}
