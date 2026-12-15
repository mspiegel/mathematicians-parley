$( tests/notations/vectors/a-row-times-a-matrix, elaborated from tests/notations/vectors.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/definitions.mm $]

${
  tests.notations.vectors.a-row-times-a-matrix $p |- ( ( ( ( ( ( A e. NN /\ B e. NN ) /\ C e. ( RR ^m ( ( 1 ... A ) X. ( 1 ... B ) ) ) ) /\ D e. ( RR ^m ( ( 1 ... A ) X. ( 1 ... 1 ) ) ) ) /\ E e. ( RR ^m ( ( 1 ... 1 ) X. ( 1 ... B ) ) ) ) /\ E = ( tpos D ( CCfld maMul <. ( 1 ... 1 ) , ( 1 ... A ) , ( 1 ... B ) >. ) C ) ) -> ( tpos D ( CCfld maMul <. ( 1 ... 1 ) , ( 1 ... A ) , ( 1 ... B ) >. ) C ) = E ) $=
    ( cn wcel wa cr c1 cfz co cxp cmap ctpos ccnfld cotp cmmul wceq simpr wb eqcom a1i mpbid ) AFGZBFGZHZCIJAKLZJBKLZMZNLZGZHZDIUHJJKLZMZNLZGZHZEIUNUIMZNLZGZHZEDOZCPUNUHUIQZRLZLZSZHZVGVFESZVBVGTVGVIUAVHEVFUBUCUD $.
$}
