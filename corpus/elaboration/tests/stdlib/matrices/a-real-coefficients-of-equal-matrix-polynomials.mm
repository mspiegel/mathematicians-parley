$( tests/stdlib/matrices/a-real-coefficients-of-equal-matrix-polynomials, elaborated from tests/stdlib/matrices.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/matrices/coefficients-of-equal-matrix-polynomials.mm $]

${
  $d m t $.
  $d A m t $.
  $d B m t $.
  $d C m t $.
  $d D m t $.
  $d E m t $.
  tests.stdlib.matrices.a-real-coefficients-of-equal-matrix-polynomials $p |- ( ( ( ( ( ( A e. NN /\ B e. NN0 ) /\ C : ( 0 ... B ) --> ( RR ^m ( ( 1 ... A ) X. ( 1 ... A ) ) ) ) /\ D : ( 0 ... B ) --> ( RR ^m ( ( 1 ... A ) X. ( 1 ... A ) ) ) ) /\ A. t e. RR ( ( ( 1 ... A ) Mat RRfld ) gsum ( m e. ( 0 ... B ) |-> ( ( ( ( 1 ... A ) X. ( 1 ... A ) ) X. { ( t ^ m ) } ) oF x. ( C ` m ) ) ) ) = ( ( ( 1 ... A ) Mat RRfld ) gsum ( m e. ( 0 ... B ) |-> ( ( ( ( 1 ... A ) X. ( 1 ... A ) ) X. { ( t ^ m ) } ) oF x. ( D ` m ) ) ) ) ) /\ E e. ( 0 ... B ) ) -> ( C ` E ) = ( D ` E ) ) $=
    ( cn wcel cn0 wa cc0 cfz co cr c1 cxp cmap wf crefld cmat cv cexp csn cfv cmul cof cmpt cgsu wceq wral simpl id syl simpr jca stdlib.matrices.coefficients-of-equal-matrix-polynomials ) BHIZCJIZKZLCMNZOPBMNZVBQZRNZDSZKZVAVDESZKZVBTUANZFVAVCAUBZFUBZUCNZUDZQZVKDUEZUFUGZNZUHZUINZVIFVAVNVKEUEZVPNZUHZUINZUJZAOUKZKZGVAIZKZWHGDUEGEUEUJWHWFWGWHVHWEWHVFVGWHUTVEWHURUSWHWFURWFWGULZWFVHURVHWEULZVHVFURVFVGULZVFUTURUTVEULZUTURURURUSULURUMUNUNUNUNUNWHWFUSWIWFVHUSWJVHVFUSWKVFUTUSWLURUSUOUNUNUNUNUPWHWFVEWIWFVHVEWJVHVFVEWKUTVEUOUNUNUNUPWHWFVGWIWFVHVGWJVFVGUOUNUNUPWHWFWEWIVHWEUOUNUPWFWGUOUPABCDEFGUQUN $.
$}
