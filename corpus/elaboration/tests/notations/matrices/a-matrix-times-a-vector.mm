$( tests/notations/matrices/a-matrix-times-a-vector, elaborated from tests/notations/matrices.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/definitions.mm $]

${
  tests.notations.matrices.a-matrix-times-a-vector $p |- ( ( ( ( ( ( A e. NN /\ B e. NN ) /\ C e. ( CC ^m ( ( 1 ... A ) X. ( 1 ... B ) ) ) ) /\ D e. ( CC ^m ( ( 1 ... B ) X. ( 1 ... 1 ) ) ) ) /\ E e. ( CC ^m ( ( 1 ... A ) X. ( 1 ... 1 ) ) ) ) /\ E = ( C ( CCfld maMul <. ( 1 ... A ) , ( 1 ... B ) , ( 1 ... 1 ) >. ) D ) ) -> ( C ( CCfld maMul <. ( 1 ... A ) , ( 1 ... B ) , ( 1 ... 1 ) >. ) D ) = E ) $=
    ( cn wcel wa cc c1 cfz co cxp cmap ccnfld cotp cmmul wceq simpr wb eqcom a1i mpbid ) AFGZBFGZHZCIJAKLZJBKLZMZNLZGZHZDIUHJJKLZMZNLZGZHZEIUGUMMZNLZGZHZECDOUGUHUMPZQLZLZRZHZVEVDERZVAVESVEVGTVFEVDUAUBUC $.
$}
