$( tests/stdlib/matrices/a-real-matrix-power-step, elaborated from tests/stdlib/matrices.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/proved.mm $]

${
  tests.stdlib.matrices.a-real-matrix-power-step $p |- ( ( ( A e. NN /\ B e. ( RR ^m ( ( 1 ... A ) X. ( 1 ... A ) ) ) ) /\ C e. NN0 ) -> ( ( C + 1 ) ( .g ` ( mulGrp ` ( ( 1 ... A ) Mat CCfld ) ) ) B ) = ( ( C ( .g ` ( mulGrp ` ( ( 1 ... A ) Mat CCfld ) ) ) B ) ( CCfld maMul <. ( 1 ... A ) , ( 1 ... A ) , ( 1 ... A ) >. ) B ) ) $=
    ( cn wcel cr c1 cfz co cxp cmap wa cn0 cfn fzfi a1i simpr cc wss gmrcmapss simpl syl sseldd gmcpowp1 ) ADEZBFGAHIZUFJZKIZEZLZCMEZLZCUFBUFNEULGAOPUJUKQULUHRUGKIZBUHUMSULUGTPULUJUIUJUKUAUEUIQUBUCUD $.
$}
