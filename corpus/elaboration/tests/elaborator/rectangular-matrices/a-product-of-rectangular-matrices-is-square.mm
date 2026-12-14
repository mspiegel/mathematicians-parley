$( tests/elaborator/rectangular-matrices/a-product-of-rectangular-matrices-is-square, elaborated from tests/elaborator/rectangular-matrices.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/proved.mm $]

${
  tests.elaborator.rectangular-matrices.a-product-of-rectangular-matrices-is-square $p |- ( ( ( ( A e. NN /\ B e. NN ) /\ C e. ( RR ^m ( ( 1 ... A ) X. ( 1 ... B ) ) ) ) /\ D e. ( RR ^m ( ( 1 ... B ) X. ( 1 ... A ) ) ) ) -> ( C ( CCfld maMul <. ( 1 ... A ) , ( 1 ... B ) , ( 1 ... A ) >. ) D ) e. ( RR ^m ( ( 1 ... A ) X. ( 1 ... A ) ) ) ) $=
    ( cn wcel wa cr c1 cfz co cxp cmap crefld cotp cmmul ccnfld wceq simpr wi simpl syl gmmamucrec mpd fzfid gmamuclr eqeltrrd ) AEFZBEFZGZCHIAJKZIBJKZLZMKZFZGZDHULUKLZMKZFZGZCDNUKULUKOZPKZKZCDQVAPKZKZHUKUKLMKUTUSVCVERZUPUSSZUTUOUSVFTUTUPUOUPUSUAZUJUOSZUBZABACDUCUBUDUTUKULUKCDUTIAUEZUTIBUEVKVJVGUFUG $.
$}
