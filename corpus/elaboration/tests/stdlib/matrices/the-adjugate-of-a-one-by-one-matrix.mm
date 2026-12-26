$( tests/stdlib/matrices/the-adjugate-of-a-one-by-one-matrix, elaborated from tests/stdlib/matrices.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/proved.mm $]

${
  tests.stdlib.matrices.the-adjugate-of-a-one-by-one-matrix $p |- ( ( ( A e. NN /\ B e. ( CC ^m ( ( 1 ... A ) X. ( 1 ... A ) ) ) ) /\ A = 1 ) -> ( ( ( 1 ... A ) maAdju CCfld ) ` B ) = ( 1r ` ( ( 1 ... A ) Mat RRfld ) ) ) $=
    ( cn wcel cc c1 cfz co cxp cmap wa wceq simpr simpl syl gmcadju1 ) ACDZBEFAGHZRIZJHZDZKZAFLZKZBAUBUCMUDUBUAUBUCNQUAMOP $.
$}
