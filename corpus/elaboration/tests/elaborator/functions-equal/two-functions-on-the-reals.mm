$( tests/elaborator/functions-equal/two-functions-on-the-reals, elaborated from tests/elaborator/functions-equal.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.elaborator.functions-equal.two-functions-on-the-reals $p |- ( ( ( A : RR --> RR /\ B : RR --> RR ) /\ A = B ) -> B = A ) $=
    ( cr wf wa wceq simpr wb eqcom a1i bicomd mpbid ) CCADZCCBDZEZABFZEZPBAFZOPGQRPRPHQBAIJKL $.
$}
