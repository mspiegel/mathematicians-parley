$( tests/elaborator/functions-equal/two-functions-on-a-set-of-reals, elaborated from tests/elaborator/functions-equal.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/definitions.mm $]

${
  tests.elaborator.functions-equal.two-functions-on-a-set-of-reals $p |- ( ( ( ( A e. ~P RR /\ B : A --> RR ) /\ C : A --> RR ) /\ B = C ) -> C = B ) $=
    ( cr cpw wcel wf wa wceq simpr wb eqcom a1i bicomd mpbid ) ADEZFZADBGZHZADCGZHZBCIZHZUBCBIZUAUBJUCUDUBUDUBKUCCBLMNO $.
$}
