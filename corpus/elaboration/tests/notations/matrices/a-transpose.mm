$( tests/notations/matrices/a-transpose, elaborated from tests/notations/matrices.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.notations.matrices.a-transpose $p |- ( ( ( ( ( A e. NN /\ B e. NN ) /\ C e. ( RR ^m ( ( 1 ... A ) X. ( 1 ... B ) ) ) ) /\ D e. ( RR ^m ( ( 1 ... B ) X. ( 1 ... A ) ) ) ) /\ D = tpos C ) -> tpos C = D ) $=
    ( cn wcel wa cr c1 cfz co cxp cmap ctpos wceq simpr wb eqcom a1i mpbid ) AEFZBEFZGZCHIAJKZIBJKZLZMKZFZGZDHUEUDLZMKZFZGZDCNZOZGZUOUNDOZUMUOPUOUQQUPDUNRST $.
$}
