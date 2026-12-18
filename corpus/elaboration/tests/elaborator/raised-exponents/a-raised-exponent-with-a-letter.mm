$( tests/elaborator/raised-exponents/a-raised-exponent-with-a-letter, elaborated from tests/elaborator/raised-exponents.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/definitions.mm $]

${
  tests.elaborator.raised-exponents.a-raised-exponent-with-a-letter $p |- ( ( ( A e. RR /\ B e. NN0 ) /\ ( A ^ ( B + 1 ) ) = 1 ) -> ( A ^ ( B + 1 ) ) = 1 ) $=
    ( cr wcel cn0 wa c1 caddc co cexp wceq simpr ) ACDBEDFABGHIJIGKL $.
$}
