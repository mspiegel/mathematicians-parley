$( tests/elaborator/raised-exponents/a-raised-exponent-cited, elaborated from tests/elaborator/raised-exponents.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.elaborator.raised-exponents.a-raised-exponent-cited $p |- ( ( ( A e. RR /\ B e. RR ) /\ C e. NN0 ) -> ( ( A - B ) ^ ( C + 1 ) ) = ( ( ( A - B ) ^ C ) x. ( A - B ) ) ) $=
    ( cr wcel wa cn0 cmin co cc c1 caddc cexp cmul wceq simpl id syl recn simpr subcld jca expp1 ) ADEZBDEZFZCGEZFZABHIZJEZUGFUICKLIMIUICMIUINIOUHUJUGUHABUHUDAJEUHUFUDUFUGPZUFUDUDUDUEPUDQRRASRUHUEBJEUHUFUEUKUDUETRBSRUAUFUGTUBUICUCR $.
$}
