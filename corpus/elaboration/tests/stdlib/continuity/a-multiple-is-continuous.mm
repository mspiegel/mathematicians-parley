$( tests/stdlib/continuity/a-multiple-is-continuous, elaborated from tests/stdlib/continuity.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/continuity/continuous-scaled.mm $]

${
  $d c k m x $.
  $d A c k m x $.
  $d B c k m x $.
  tests.stdlib.continuity.a-multiple-is-continuous $p |- ( ( ( A e. ~P RR /\ B : A --> RR ) /\ ( A C_ dom B /\ A. c e. A A. k e. RR ( 0 < k -> E. m e. RR ( 0 < m /\ A. x e. A ( ( abs ` ( x - c ) ) < m -> ( abs ` ( ( B ` x ) - ( B ` c ) ) ) < k ) ) ) ) ) -> ( A C_ dom ( ( dom B X. { 5 } ) oF x. B ) /\ A. c e. A A. k e. RR ( 0 < k -> E. m e. RR ( 0 < m /\ A. x e. A ( ( abs ` ( x - c ) ) < m -> ( abs ` ( ( ( ( dom B X. { 5 } ) oF x. B ) ` x ) - ( ( ( dom B X. { 5 } ) oF x. B ) ` c ) ) ) < k ) ) ) ) ) $=
    ( cr cpw wcel wf wa cdm wss cc0 cv clt wbr cmin co cabs cfv wi wral wrex c5 csn cxp cmul cof simpl id syl simpr jca 5re a1i stdlib.continuity.continuous-scaled ) BGHZIZBGCJZKZBCLZMZNDOZPQZNEOZPQZAOZFOZRSZTUAZVFPQZVHCUAZVICUAZRSZTUAZVDPQZUBZABUCZKZEGUDZUBZDGUCZFBUCZKZKZVAUEGIZKZWEKBVBUEUFZUGZCUHUIZSZLMVEVGVLVHWLUAVIWLUARSTUAVDPQUBABUCKEGUDUBDGUCFBUCKWFWHWEWFVAWGWFUSUTWFVAUSVAWEUJZVAUSUSUSUTUJUSUKULULWFVAUTWMUSUTUMULUNWGWFUOUPUNVAWEUMUNABCUEDEFUQUL $.
$}
