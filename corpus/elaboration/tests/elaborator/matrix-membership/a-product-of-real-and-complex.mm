$( tests/elaborator/matrix-membership/a-product-of-real-and-complex, elaborated from tests/elaborator/matrix-membership.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/proved.mm $]

${
  tests.elaborator.matrix-membership.a-product-of-real-and-complex $p |- ( ( ( A e. NN /\ B e. ( CC ^m ( ( 1 ... A ) X. ( 1 ... A ) ) ) ) /\ C e. ( RR ^m ( ( 1 ... A ) X. ( 1 ... A ) ) ) ) -> ( C ( CCfld maMul <. ( 1 ... A ) , ( 1 ... A ) , ( 1 ... A ) >. ) B ) e. ( CC ^m ( ( 1 ... A ) X. ( 1 ... A ) ) ) ) $=
    ( cn wcel cc c1 cfz co cxp cmap wa cr fzfid simpr gmcress simpl syl gmcamuclr ) ADEZBFGAHIZUAJZKIZEZLZCMUBKIZEZLZUAUAUACBUHGANZUIUIUHUBCUEUGOPUHUEUDUEUGQTUDORS $.
$}
