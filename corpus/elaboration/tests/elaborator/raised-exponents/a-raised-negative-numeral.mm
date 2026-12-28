$( tests/elaborator/raised-exponents/a-raised-negative-numeral, elaborated from tests/elaborator/raised-exponents.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.elaborator.raised-exponents.a-raised-negative-numeral $p |- ( ( ( A e. RR /\ -. A = 0 ) /\ ( A ^ -u 2 ) = 1 ) -> ( A ^ -u 2 ) = 1 ) $=
    ( cr wcel cc0 wceq wn wa c2 cneg cexp co c1 simpr ) ABCADEFGAHIJKLEM $.
$}
