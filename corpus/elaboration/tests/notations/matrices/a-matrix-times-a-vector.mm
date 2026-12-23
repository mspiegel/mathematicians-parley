$( tests/notations/matrices/a-matrix-times-a-vector, elaborated from tests/notations/matrices.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.notations.matrices.a-matrix-times-a-vector $p |- ( ( ( ( ( ( A e. NN /\ B e. NN ) /\ C e. ( CC ^m ( ( 1 ... A ) X. ( 1 ... B ) ) ) ) /\ D e. ( CC ^m ( ( 1 ... B ) X. ( 1 ... 1 ) ) ) ) /\ E e. ( CC ^m ( ( 1 ... A ) X. ( 1 ... 1 ) ) ) ) /\ E = ( C ( CCfld maMul <. ( 1 ... A ) , ( 1 ... B ) , ( 1 ... 1 ) >. ) D ) ) -> ( C ( CCfld maMul <. ( 1 ... A ) , ( 1 ... B ) , ( 1 ... 1 ) >. ) D ) = E ) $=
    ( cn wcel wa cc c1 cfz co cxp cmap ccnfld cotp cmmul wceq simpr wb eqcom a1i mpbid ) AFGZBFGZHZCIJAKLZJBKLZMZNLZGZHZDIUHJJKLZMZNLZGZHZEIUGUMMZNLZGZHZECDOUGUHUMPZQLZLZRZHZVEVDERZVAVESVEVGTVFEVDUAUBUC $.
$}
