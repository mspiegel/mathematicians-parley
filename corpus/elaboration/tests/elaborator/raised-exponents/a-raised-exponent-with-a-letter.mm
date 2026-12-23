$( tests/elaborator/raised-exponents/a-raised-exponent-with-a-letter, elaborated from tests/elaborator/raised-exponents.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.elaborator.raised-exponents.a-raised-exponent-with-a-letter $p |- ( ( ( A e. RR /\ B e. NN0 ) /\ ( A ^ ( B + 1 ) ) = 1 ) -> ( A ^ ( B + 1 ) ) = 1 ) $=
    ( cr wcel cn0 wa c1 caddc co cexp wceq simpr ) ACDBEDFABGHIJIGKL $.
$}
