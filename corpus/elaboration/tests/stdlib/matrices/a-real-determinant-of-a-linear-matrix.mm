$( tests/stdlib/matrices/a-real-determinant-of-a-linear-matrix, elaborated from tests/stdlib/matrices.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/matrices/determinant-of-a-linear-matrix.mm $]

${
  $d c k t $.
  $d A c k t $.
  $d B c k t $.
  $d C c k t $.
  tests.stdlib.matrices.a-real-determinant-of-a-linear-matrix $p |- ( ( ( A e. NN0 /\ B e. ( RR ^m ( ( 1 ... A ) X. ( 1 ... A ) ) ) ) /\ C e. ( RR ^m ( ( 1 ... A ) X. ( 1 ... A ) ) ) ) -> E. c e. ( RR ^m ( 0 ... A ) ) A. t e. RR ( ( ( 1 ... A ) maDet RRfld ) ` ( ( ( ( ( 1 ... A ) X. ( 1 ... A ) ) X. { t } ) oF x. B ) oF - C ) ) = sum_ k e. ( 0 ... A ) ( ( c ` k ) x. ( t ^ k ) ) ) $=
    ( cn0 wcel cr c1 cfz co cxp cmap wa cv csn cmul cof cmin crefld cmdat cfv cc0 cexp csu wceq wral wrex simpl id syl simpld simprd jca stdlib.matrices.determinant-of-a-linear-matrix ) BGHZCIJBKLZURMZNLZHZOZDUTHZOZVDUSAPZQMCRSLDTSLURUAUBLUCUDBKLZEPZFPUCVEVGUELRLEUFUGAIUHFIVFNLUIVDVBVCVDUQVAVDVBUQVBVCUJVBUQUQUQVAUJUQUKULULVDUQVAVDVBVCVDUKZUMUNUOVDVBVCVHUNUOABCDEFUPUL $.
$}
