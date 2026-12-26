$( tests/stdlib/matrices/a-real-transpose-of-a-product, elaborated from tests/stdlib/matrices.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/proved.mm $]

${
  tests.stdlib.matrices.a-real-transpose-of-a-product $p |- ( ( ( ( ( A e. NN /\ B e. NN ) /\ C e. NN ) /\ D e. ( RR ^m ( ( 1 ... A ) X. ( 1 ... B ) ) ) ) /\ E e. ( RR ^m ( ( 1 ... B ) X. ( 1 ... C ) ) ) ) -> tpos ( D ( CCfld maMul <. ( 1 ... A ) , ( 1 ... B ) , ( 1 ... C ) >. ) E ) = ( tpos E ( CCfld maMul <. ( 1 ... C ) , ( 1 ... B ) , ( 1 ... A ) >. ) tpos D ) ) $=
    ( cn wcel wa cr c1 cfz co cxp cmap cfn fzfi a1i cc wss gmrcmapss simpl simpr syl sseldd gmctposmul ) AFGZBFGZHZCFGZHZDIJAKLZJBKLZMZNLZGZHZEIULJCKLZMZNLZGZHZUQUKULDEUKOGVAJAPQULOGVAJBPQUQOGVAJCPQVAUNRUMNLZDUNVBSVAUMTQVAUPUOUPUTUAUJUOUBUCUDVAUSRURNLZEUSVCSVAURTQUPUTUBUDUE $.
$}
