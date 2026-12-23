$( tests/notations/vectors/an-outer-product, elaborated from tests/notations/vectors.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.notations.vectors.an-outer-product $p |- ( ( ( ( A e. NN /\ B e. ( RR ^m ( ( 1 ... A ) X. ( 1 ... 1 ) ) ) ) /\ C e. ( RR ^m ( ( 1 ... A ) X. ( 1 ... A ) ) ) ) /\ C = ( B ( CCfld maMul <. ( 1 ... A ) , ( 1 ... 1 ) , ( 1 ... A ) >. ) tpos B ) ) -> ( B ( CCfld maMul <. ( 1 ... A ) , ( 1 ... 1 ) , ( 1 ... A ) >. ) tpos B ) = C ) $=
    ( cn wcel cr c1 cfz co cxp cmap wa ctpos ccnfld cotp cmmul wceq simpr wb eqcom a1i mpbid ) ADEZBFGAHIZGGHIZJZKIZEZLZCFUDUDJZKIZEZLZCBBMZNUDUEUDOZPIZIZQZLZURUQCQZUMURRURUTSUSCUQTUAUB $.
$}
