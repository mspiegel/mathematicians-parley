$( tests/stdlib/calculus/closed-between-two-inner-points, elaborated from tests/stdlib/calculus.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.stdlib.calculus.closed-between-two-inner-points $p |- ( ( ( ( A e. RR /\ B e. RR ) /\ C e. ( A (,) B ) ) /\ D e. ( A (,) B ) ) -> ( C [,] D ) C_ ( A (,) B ) ) $=
    ( cr wcel wa cioo co cicc wss simpl simpr syl jca iccssioo2 ) AEFZBEFZGZCABHIZFZGZDTFZGZUAUCGCDJITKUDUAUCUDUBUAUBUCLSUAMNUBUCMOABCDPN $.
$}
