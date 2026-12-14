$( tests/elaborator/rectangular-matrices/a-rectangular-function-value, elaborated from tests/elaborator/rectangular-matrices.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/proved.mm $]

${
  tests.elaborator.rectangular-matrices.a-rectangular-function-value $p |- ( ( ( ( ( A e. NN /\ B e. NN ) /\ C : ( 0 ... A ) --> ( CC ^m ( ( 1 ... A ) X. ( 1 ... B ) ) ) ) /\ D e. ( CC ^m ( ( 1 ... B ) X. ( 1 ... B ) ) ) ) /\ E e. ( 0 ... A ) ) -> ( ( C ` E ) ( CCfld maMul <. ( 1 ... A ) , ( 1 ... B ) , ( 1 ... B ) >. ) D ) e. ( CC ^m ( ( 1 ... A ) X. ( 1 ... B ) ) ) ) $=
    ( cn wcel wa cc0 cfz co cc c1 cxp cmap wf cfv fzfid simpl simpr syl id simprd ffvelcdm syl2anc gmcamuclr ) AFGZBFGZHZIAJKZLMAJKZMBJKZNZOKZCPZHZDLULULNZOKZGZHZEUJGZHZUKULULECQZDVBMARVBMBRZVDVBUOVAVCUNGVBUTUOUTVASZUTUPUOUPUSSUIUOTUAUAVBUTVAVBUBUCUJUNECUDUEVBUTUSVEUPUSTUAUF $.
$}
