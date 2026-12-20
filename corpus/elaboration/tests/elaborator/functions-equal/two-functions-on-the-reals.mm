$( tests/elaborator/functions-equal/two-functions-on-the-reals, elaborated from tests/elaborator/functions-equal.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/definitions.mm $]

${
  tests.elaborator.functions-equal.two-functions-on-the-reals $p |- ( ( ( A : RR --> RR /\ B : RR --> RR ) /\ A = B ) -> B = A ) $=
    ( cr wf wa wceq simpr wb eqcom a1i bicomd mpbid ) CCADZCCBDZEZABFZEZPBAFZOPGQRPRPHQBAIJKL $.
$}
