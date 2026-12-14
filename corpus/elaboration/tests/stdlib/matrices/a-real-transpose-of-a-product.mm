$( tests/stdlib/matrices/a-real-transpose-of-a-product, elaborated from tests/stdlib/matrices.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/proved.mm $]

${
  tests.stdlib.matrices.a-real-transpose-of-a-product $p |- ( ( ( ( ( A e. NN /\ B e. NN ) /\ C e. NN ) /\ D e. ( RR ^m ( ( 1 ... A ) X. ( 1 ... B ) ) ) ) /\ E e. ( RR ^m ( ( 1 ... B ) X. ( 1 ... C ) ) ) ) -> tpos ( D ( CCfld maMul <. ( 1 ... A ) , ( 1 ... B ) , ( 1 ... C ) >. ) E ) = ( tpos E ( CCfld maMul <. ( 1 ... C ) , ( 1 ... B ) , ( 1 ... A ) >. ) tpos D ) ) $=
    ( cn wcel wa cr c1 cfz co cxp cmap cfn fzfi a1i cc wss gmrcmapss simpl simpr syl sseldd gmctposmul ) AFGZBFGZHZCFGZHZDIJAKLZJBKLZMZNLZGZHZEIULJCKLZMZNLZGZHZUQUKULDEUKOGVAJAPQULOGVAJBPQUQOGVAJCPQVAUNRUMNLZDUNVBSVAUMTQVAUPUOUPUTUAUJUOUBUCUDVAUSRURNLZEUSVCSVAURTQUPUTUBUDUE $.
$}
