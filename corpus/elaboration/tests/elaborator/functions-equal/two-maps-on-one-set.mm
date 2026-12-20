$( tests/elaborator/functions-equal/two-maps-on-one-set, elaborated from tests/elaborator/functions-equal.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/definitions.mm $]

${
  tests.elaborator.functions-equal.two-maps-on-one-set $p |- ( ( ( ( ( A e. _V /\ B e. _V ) /\ C : A --> B ) /\ D : A --> B ) /\ C = D ) -> D = C ) $=
    ( cvv wcel wa wf wceq simpr wb eqcom a1i bicomd mpbid ) AEFZBEFZGZABCHZGZABDHZGZCDIZGZUCDCIZUBUCJUDUEUCUEUCKUDDCLMNO $.
$}
