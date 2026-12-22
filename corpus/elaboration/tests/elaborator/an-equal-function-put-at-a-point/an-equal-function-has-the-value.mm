$( tests/elaborator/an-equal-function-put-at-a-point/an-equal-function-has-the-value, elaborated from tests/elaborator/an-equal-function-put-at-a-point.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/definitions.mm $]

${
  tests.elaborator.an-equal-function-put-at-a-point.an-equal-function-has-the-value $p |- ( ( ( ( ( ( A e. ~P RR /\ B : A --> RR ) /\ C : A --> RR ) /\ D e. A ) /\ B = C ) /\ ( B ` D ) = 2 ) -> ( C ` D ) = 2 ) $=
    ( cr cpw wcel wf wa wceq cfv c2 simpr simpl syl fveq1d eqeq1d mpbid ) AEFZGZAEBHZIZAECHZIZDAGZIZBCJZIZDBKZLJZIZUJDCKZLJUHUJMUKUIULLUKDBCUKUHUGUHUJNUFUGMOPQR $.
$}
