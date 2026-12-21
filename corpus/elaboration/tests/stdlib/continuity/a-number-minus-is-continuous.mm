$( tests/stdlib/continuity/a-number-minus-is-continuous, elaborated from tests/stdlib/continuity.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/continuity/continuous-number-minus.mm $]

${
  $d c k m x $.
  $d A c k m x $.
  $d B c k m x $.
  tests.stdlib.continuity.a-number-minus-is-continuous $p |- ( ( ( A e. ~P RR /\ B : A --> RR ) /\ ( A C_ dom B /\ A. c e. A A. k e. RR ( 0 < k -> E. m e. RR ( 0 < m /\ A. x e. A ( ( abs ` ( x - c ) ) < m -> ( abs ` ( ( B ` x ) - ( B ` c ) ) ) < k ) ) ) ) ) -> ( A C_ dom ( ( dom B X. { 4 } ) oF - B ) /\ A. c e. A A. k e. RR ( 0 < k -> E. m e. RR ( 0 < m /\ A. x e. A ( ( abs ` ( x - c ) ) < m -> ( abs ` ( ( ( ( dom B X. { 4 } ) oF - B ) ` x ) - ( ( ( dom B X. { 4 } ) oF - B ) ` c ) ) ) < k ) ) ) ) ) $=
    ( cr cpw wcel wf wa cdm wss cc0 cv clt wbr cmin co cabs cfv wi wral wrex c4 csn cxp cof simpl id syl simpr jca 4re a1i stdlib.continuity.continuous-number-minus ) BGHZIZBGCJZKZBCLZMZNDOZPQZNEOZPQZAOZFOZRSZTUAZVEPQZVGCUAZVHCUAZRSZTUAZVCPQZUBZABUCZKZEGUDZUBZDGUCZFBUCZKZKZUTUEGIZKZWDKBVAUEUFZUGZCRUHZSZLMVDVFVKVGWKUAVHWKUARSTUAVCPQUBABUCKEGUDUBDGUCFBUCKWEWGWDWEUTWFWEURUSWEUTURUTWDUIZUTURURURUSUIURUJUKUKWEUTUSWLURUSULUKUMWFWEUNUOUMUTWDULUMABCUEDEFUPUK $.
$}
