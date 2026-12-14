$( tests/stdlib/sums/product-single-complex, elaborated from tests/stdlib/sums.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/definitions.mm $]

${
  $d A k $.
  $d B k $.
  tests.stdlib.sums.product-single-complex $p |- ( ( A e. ZZ /\ B : ( A ... A ) --> CC ) -> prod_ k e. ( A ... A ) ( B ` k ) = ( B ` A ) ) $=
    ( cz wcel cfz co cc wf wa cfv cv cprod wceq simpl id syl simpr wi elfz3 a1i mpd ffvelcdmd jca fveq2d fprod1 ) ADEZAAFGZHBIZJZUGABKZHEZJUHCLZBKZCMUKNUJUGULUJUGUGUGUIOZUGPZQZUJUHHABUGUIRUJUGAUHEZUQUGURSUJATUAUBUCUDUNUKCAUMANZUMABUSPUEUFQ $.
$}
