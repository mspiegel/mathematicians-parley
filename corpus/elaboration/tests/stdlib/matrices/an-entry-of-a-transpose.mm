$( tests/stdlib/matrices/an-entry-of-a-transpose, elaborated from tests/stdlib/matrices.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.stdlib.matrices.an-entry-of-a-transpose $p |- ( ( ( ( ( A e. NN /\ B e. NN ) /\ C e. ( CC ^m ( ( 1 ... A ) X. ( 1 ... B ) ) ) ) /\ D e. ( 1 ... B ) ) /\ E e. ( 1 ... A ) ) -> ( D tpos C E ) = ( E C D ) ) $=
    ( ctpos co wceq cn wcel wa cc c1 cfz cxp cmap ovtpos a1i ) DECFGEDCGHAIJBIJKCLMANGZMBNGZOPGJKDTJKESJKDECQR $.
$}
