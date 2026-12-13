$( tests/stdlib/matrices/an-entry-of-a-transpose, elaborated from tests/stdlib/matrices.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/definitions.mm $]

${
  tests.stdlib.matrices.an-entry-of-a-transpose $p |- ( ( ( ( ( A e. NN /\ B e. NN ) /\ C e. ( CC ^m ( ( 1 ... A ) X. ( 1 ... B ) ) ) ) /\ D e. ( 1 ... B ) ) /\ E e. ( 1 ... A ) ) -> ( D tpos C E ) = ( E C D ) ) $=
    ( ctpos co wceq cn wcel wa cc c1 cfz cxp cmap ovtpos a1i ) DECFGEDCGHAIJBIJKCLMANGZMBNGZOPGJKDTJKESJKDECQR $.
$}
