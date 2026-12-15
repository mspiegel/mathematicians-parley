$( tests/notations/vectors/an-outer-product, elaborated from tests/notations/vectors.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/definitions.mm $]

${
  tests.notations.vectors.an-outer-product $p |- ( ( ( ( A e. NN /\ B e. ( RR ^m ( ( 1 ... A ) X. ( 1 ... 1 ) ) ) ) /\ C e. ( RR ^m ( ( 1 ... A ) X. ( 1 ... A ) ) ) ) /\ C = ( B ( CCfld maMul <. ( 1 ... A ) , ( 1 ... 1 ) , ( 1 ... A ) >. ) tpos B ) ) -> ( B ( CCfld maMul <. ( 1 ... A ) , ( 1 ... 1 ) , ( 1 ... A ) >. ) tpos B ) = C ) $=
    ( cn wcel cr c1 cfz co cxp cmap wa ctpos ccnfld cotp cmmul wceq simpr wb eqcom a1i mpbid ) ADEZBFGAHIZGGHIZJZKIZEZLZCFUDUDJZKIZEZLZCBBMZNUDUEUDOZPIZIZQZLZURUQCQZUMURRURUTSUSCUQTUAUB $.
$}
