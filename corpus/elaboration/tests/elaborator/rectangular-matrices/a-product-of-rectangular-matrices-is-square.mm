$( tests/elaborator/rectangular-matrices/a-product-of-rectangular-matrices-is-square, elaborated from tests/elaborator/rectangular-matrices.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/proved.mm $]

${
  tests.elaborator.rectangular-matrices.a-product-of-rectangular-matrices-is-square $p |- ( ( ( ( A e. NN /\ B e. NN ) /\ C e. ( RR ^m ( ( 1 ... A ) X. ( 1 ... B ) ) ) ) /\ D e. ( RR ^m ( ( 1 ... B ) X. ( 1 ... A ) ) ) ) -> ( C ( CCfld maMul <. ( 1 ... A ) , ( 1 ... B ) , ( 1 ... A ) >. ) D ) e. ( RR ^m ( ( 1 ... A ) X. ( 1 ... A ) ) ) ) $=
    ( cn wcel wa cr c1 cfz co cxp cmap crefld cotp cmmul ccnfld wceq simpr wi simpl syl gmmamucrec mpd fzfid gmamuclr eqeltrrd ) AEFZBEFZGZCHIAJKZIBJKZLZMKZFZGZDHULUKLZMKZFZGZCDNUKULUKOZPKZKZCDQVAPKZKZHUKUKLMKUTUSVCVERZUPUSSZUTUOUSVFTUTUPUOUPUSUAZUJUOSZUBZABACDUCUBUDUTUKULUKCDUTIAUEZUTIBUEVKVJVGUFUG $.
$}
