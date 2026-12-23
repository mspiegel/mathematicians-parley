$( tests/notations/matrices/a-product-of-matrices, elaborated from tests/notations/matrices.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.notations.matrices.a-product-of-matrices $p |- ( ( ( ( ( ( ( A e. NN /\ B e. NN ) /\ C e. NN ) /\ D e. ( RR ^m ( ( 1 ... A ) X. ( 1 ... B ) ) ) ) /\ E e. ( RR ^m ( ( 1 ... B ) X. ( 1 ... C ) ) ) ) /\ F e. ( RR ^m ( ( 1 ... A ) X. ( 1 ... C ) ) ) ) /\ F = ( D ( CCfld maMul <. ( 1 ... A ) , ( 1 ... B ) , ( 1 ... C ) >. ) E ) ) -> ( D ( CCfld maMul <. ( 1 ... A ) , ( 1 ... B ) , ( 1 ... C ) >. ) E ) = F ) $=
    ( cn wcel wa cr c1 cfz co cxp cmap ccnfld cotp cmmul wceq simpr wb eqcom a1i mpbid ) AGHZBGHZIZCGHZIZDJKALMZKBLMZNZOMZHZIZEJUKKCLMZNZOMZHZIZFJUJUPNZOMZHZIZFDEPUJUKUPQZRMZMZSZIZVHVGFSZVDVHTVHVJUAVIFVGUBUCUD $.
$}
