$( tests/stdlib/matrices/the-adjugate-of-a-one-by-one-matrix, elaborated from tests/stdlib/matrices.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/proved.mm $]

${
  tests.stdlib.matrices.the-adjugate-of-a-one-by-one-matrix $p |- ( ( ( A e. NN /\ B e. ( CC ^m ( ( 1 ... A ) X. ( 1 ... A ) ) ) ) /\ A = 1 ) -> ( ( ( 1 ... A ) maAdju CCfld ) ` B ) = ( 1r ` ( ( 1 ... A ) Mat RRfld ) ) ) $=
    ( cn wcel cc c1 cfz co cxp cmap wa wceq simpr simpl syl gmcadju1 ) ACDZBEFAGHZRIZJHZDZKZAFLZKZBAUBUCMUDUBUAUBUCNQUAMOP $.
$}
