$( tests/elaborator/matrix-membership/a-product-of-real-and-complex, elaborated from tests/elaborator/matrix-membership.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/proved.mm $]

${
  tests.elaborator.matrix-membership.a-product-of-real-and-complex $p |- ( ( ( A e. NN /\ B e. ( CC ^m ( ( 1 ... A ) X. ( 1 ... A ) ) ) ) /\ C e. ( RR ^m ( ( 1 ... A ) X. ( 1 ... A ) ) ) ) -> ( C ( CCfld maMul <. ( 1 ... A ) , ( 1 ... A ) , ( 1 ... A ) >. ) B ) e. ( CC ^m ( ( 1 ... A ) X. ( 1 ... A ) ) ) ) $=
    ( cn wcel cc c1 cfz co cxp cmap wa cr fzfid simpr gmcress simpl syl gmcamuclr ) ADEZBFGAHIZUAJZKIZEZLZCMUBKIZEZLZUAUAUACBUHGANZUIUIUHUBCUEUGOPUHUEUDUEUGQTUDORS $.
$}
