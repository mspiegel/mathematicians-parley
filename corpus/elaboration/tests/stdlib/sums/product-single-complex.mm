$( tests/stdlib/sums/product-single-complex, elaborated from tests/stdlib/sums.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  $d A k $.
  $d B k $.
  tests.stdlib.sums.product-single-complex $p |- ( ( A e. ZZ /\ B : ( A ... A ) --> CC ) -> prod_ k e. ( A ... A ) ( B ` k ) = ( B ` A ) ) $=
    ( cz wcel cfz co cc wf wa cfv cv cprod wceq simpl id syl simpr wi elfz3 a1i mpd ffvelcdmd jca fveq2d fprod1 ) ADEZAAFGZHBIZJZUGABKZHEZJUHCLZBKZCMUKNUJUGULUJUGUGUGUIOZUGPZQZUJUHHABUGUIRUJUGAUHEZUQUGURSUJATUAUBUCUDUNUKCAUMANZUMABUSPUEUFQ $.
$}
