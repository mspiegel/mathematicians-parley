$( tests/stdlib/matrices/a-real-adjugate-of-a-characteristic-matrix, elaborated from tests/stdlib/matrices.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/matrices/adjugate-of-a-characteristic-matrix.mm $]

${
  $d k m t $.
  $d A k m t $.
  $d B k m t $.
  tests.stdlib.matrices.a-real-adjugate-of-a-characteristic-matrix $p |- ( ( A e. NN /\ B e. ( RR ^m ( ( 1 ... A ) X. ( 1 ... A ) ) ) ) -> E. m e. ( ( RR ^m ( ( 1 ... A ) X. ( 1 ... A ) ) ) ^m ( 0 ... ( A - 1 ) ) ) A. t e. RR ( ( ( 1 ... A ) maAdju CCfld ) ` ( ( ( ( ( 1 ... A ) X. ( 1 ... A ) ) X. { t } ) oF x. ( 1r ` ( ( 1 ... A ) Mat RRfld ) ) ) oF - B ) ) = ( ( ( 1 ... A ) Mat CCfld ) gsum ( k e. ( 0 ... ( A - 1 ) ) |-> ( ( ( ( 1 ... A ) X. ( 1 ... A ) ) X. { ( t ^ k ) } ) oF x. ( m ` k ) ) ) ) ) $=
    ( cn wcel cr c1 cfz co cxp cmap wa cv csn crefld cmat cur cfv cmul cof cmin ccnfld cmadu cc0 cexp cmpt cgsu wceq wral wrex simpl id syl simprd jca stdlib.matrices.adjugate-of-a-characteristic-matrix ) BFGZCHIBJKZUTLZMKZGZNZVDVAAOZPLUTQRKSTUAUBZKCUCUBKUTUDUEKTUTUDRKDUFBIUCKZJKZVAVEDOZUGKPLVIEOTVFKUHUIKUJAHUKEVBVHMKULVDUSVCVDUSUSUSVCUMUSUNUOVDUSVCVDUNUPUQABCDEURUO $.
$}
