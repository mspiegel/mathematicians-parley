$( tests/notations/vectors/a-row-times-a-matrix, elaborated from tests/notations/vectors.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.notations.vectors.a-row-times-a-matrix $p |- ( ( ( ( ( ( A e. NN /\ B e. NN ) /\ C e. ( RR ^m ( ( 1 ... A ) X. ( 1 ... B ) ) ) ) /\ D e. ( RR ^m ( ( 1 ... A ) X. ( 1 ... 1 ) ) ) ) /\ E e. ( RR ^m ( ( 1 ... 1 ) X. ( 1 ... B ) ) ) ) /\ E = ( tpos D ( CCfld maMul <. ( 1 ... 1 ) , ( 1 ... A ) , ( 1 ... B ) >. ) C ) ) -> ( tpos D ( CCfld maMul <. ( 1 ... 1 ) , ( 1 ... A ) , ( 1 ... B ) >. ) C ) = E ) $=
    ( cn wcel wa cr c1 cfz co cxp cmap ctpos ccnfld cotp cmmul wceq simpr wb eqcom a1i mpbid ) AFGZBFGZHZCIJAKLZJBKLZMZNLZGZHZDIUHJJKLZMZNLZGZHZEIUNUIMZNLZGZHZEDOZCPUNUHUIQZRLZLZSZHZVGVFESZVBVGTVGVIUAVHEVFUBUCUD $.
$}
