$( tests/stdlib/matrices/a-real-entrywise-polynomial, elaborated from tests/stdlib/matrices.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/matrices/entrywise-polynomial.mm $]

${
  $d c i j k m t $.
  $d A c i j k m t $.
  $d B c i j k m t $.
  $d C c i j k m t $.
  tests.stdlib.matrices.a-real-entrywise-polynomial $p |- ( ( ( ( A e. NN /\ B e. NN0 ) /\ C : RR --> ( RR ^m ( ( 1 ... A ) X. ( 1 ... A ) ) ) ) /\ A. i e. ( 1 ... A ) A. j e. ( 1 ... A ) E. c e. ( RR ^m ( 0 ... B ) ) A. t e. RR ( i ( C ` t ) j ) = sum_ k e. ( 0 ... B ) ( ( c ` k ) x. ( t ^ k ) ) ) -> E. m e. ( ( RR ^m ( ( 1 ... A ) X. ( 1 ... A ) ) ) ^m ( 0 ... B ) ) A. t e. RR ( C ` t ) = ( ( ( 1 ... A ) Mat CCfld ) gsum ( k e. ( 0 ... B ) |-> ( ( ( ( 1 ... A ) X. ( 1 ... A ) ) X. { ( t ^ k ) } ) oF x. ( m ` k ) ) ) ) ) $=
    ( cn wcel cn0 wa cr c1 cfz co cxp cmap wf cv cfv cc0 cexp cmul csu wceq wral wrex ccnfld cmat csn cof cmpt cgsu simpl id syl simpr jca stdlib.matrices.entrywise-polynomial ) BJKZCLKZMZNNOBPQZVERZSQZDTZMZEUAZFUAZAUAZDUBZQZUCCPQZGUAZIUAZUBZVLVPUDQZUEQZGUFZUGZANUHZINVOSQZUIZFVEUHZEVEUHZMZWHVMVEUJUKQGVOVFVSULRVPHUAUBUEUMQUNUOQUGANUHHVGVOSQUIWHVIWGWHVDVHWHVBVCWHVIVBVIWGUPZVIVDVBVDVHUPZVDVBVBVBVCUPVBUQURURURWHVIVCWIVIVDVCWJVBVCUSURURUTWHVIVHWIVDVHUSURUTVIWGUSUTABCDEFGHIVAUR $.
$}
