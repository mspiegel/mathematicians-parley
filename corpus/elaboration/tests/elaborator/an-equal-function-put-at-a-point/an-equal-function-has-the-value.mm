$( tests/elaborator/an-equal-function-put-at-a-point/an-equal-function-has-the-value, elaborated from tests/elaborator/an-equal-function-put-at-a-point.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.elaborator.an-equal-function-put-at-a-point.an-equal-function-has-the-value $p |- ( ( ( ( ( ( A e. ~P RR /\ B : A --> RR ) /\ C : A --> RR ) /\ D e. A ) /\ B = C ) /\ ( B ` D ) = 2 ) -> ( C ` D ) = 2 ) $=
    ( cr cpw wcel wf wa wceq cfv c2 simpr simpl syl fveq1d eqeq1d mpbid ) AEFZGZAEBHZIZAECHZIZDAGZIZBCJZIZDBKZLJZIZUJDCKZLJUHUJMUKUIULLUKDBCUKUHUGUHUJNUFUGMOPQR $.
$}
