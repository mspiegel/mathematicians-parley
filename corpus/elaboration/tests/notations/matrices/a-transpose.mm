$( tests/notations/matrices/a-transpose, elaborated from tests/notations/matrices.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/definitions.mm $]

${
  tests.notations.matrices.a-transpose $p |- ( ( ( ( ( A e. NN /\ B e. NN ) /\ C e. ( RR ^m ( ( 1 ... A ) X. ( 1 ... B ) ) ) ) /\ D e. ( RR ^m ( ( 1 ... B ) X. ( 1 ... A ) ) ) ) /\ D = tpos C ) -> tpos C = D ) $=
    ( cn wcel wa cr c1 cfz co cxp cmap ctpos wceq simpr wb eqcom a1i mpbid ) AEFZBEFZGZCHIAJKZIBJKZLZMKZFZGZDHUEUDLZMKZFZGZDCNZOZGZUOUNDOZUMUOPUOUQQUPDUNRST $.
$}
