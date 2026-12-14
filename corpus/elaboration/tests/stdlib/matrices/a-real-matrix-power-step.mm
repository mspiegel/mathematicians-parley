$( tests/stdlib/matrices/a-real-matrix-power-step, elaborated from tests/stdlib/matrices.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/proved.mm $]

${
  tests.stdlib.matrices.a-real-matrix-power-step $p |- ( ( ( A e. NN /\ B e. ( RR ^m ( ( 1 ... A ) X. ( 1 ... A ) ) ) ) /\ C e. NN0 ) -> ( ( C + 1 ) ( .g ` ( mulGrp ` ( ( 1 ... A ) Mat CCfld ) ) ) B ) = ( ( C ( .g ` ( mulGrp ` ( ( 1 ... A ) Mat CCfld ) ) ) B ) ( CCfld maMul <. ( 1 ... A ) , ( 1 ... A ) , ( 1 ... A ) >. ) B ) ) $=
    ( cn wcel cr c1 cfz co cxp cmap wa cn0 cfn fzfi a1i simpr cc wss gmrcmapss simpl syl sseldd gmcpowp1 ) ADEZBFGAHIZUFJZKIZEZLZCMEZLZCUFBUFNEULGAOPUJUKQULUHRUGKIZBUHUMSULUGTPULUJUIUJUKUAUEUIQUBUCUD $.
$}
