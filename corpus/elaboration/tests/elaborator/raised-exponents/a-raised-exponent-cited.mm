$( tests/elaborator/raised-exponents/a-raised-exponent-cited, elaborated from tests/elaborator/raised-exponents.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/definitions.mm $]

${
  tests.elaborator.raised-exponents.a-raised-exponent-cited $p |- ( ( ( A e. RR /\ B e. RR ) /\ C e. NN0 ) -> ( ( A - B ) ^ ( C + 1 ) ) = ( ( ( A - B ) ^ C ) x. ( A - B ) ) ) $=
    ( cr wcel wa cn0 cmin co cc c1 caddc cexp cmul wceq simpl id syl recn simpr subcld jca expp1 ) ADEZBDEZFZCGEZFZABHIZJEZUGFUICKLIMIUICMIUINIOUHUJUGUHABUHUDAJEUHUFUDUFUGPZUFUDUDUDUEPUDQRRASRUHUEBJEUHUFUEUKUDUETRBSRUAUFUGTUBUICUCR $.
$}
