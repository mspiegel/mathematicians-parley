$( tests/stdlib/derivatives/a-multiple-has-the-multiple-of-the-derivative, elaborated from tests/stdlib/derivatives.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/derivatives/derivative-scaled.mm $]

${
  $d k m x $.
  $d A k m x $.
  $d B k m x $.
  $d C k m x $.
  $d D k m x $.
  $d E k m x $.
  tests.stdlib.derivatives.a-multiple-has-the-multiple-of-the-derivative $p |- ( ( ( ( ( ( A e. ~P RR /\ B : A --> RR ) /\ C e. RR ) /\ D e. RR ) /\ E e. RR ) /\ A. k e. RR ( 0 < k -> E. m e. RR ( ( 0 < m /\ ( ( C - m ) (,) ( C + m ) ) C_ dom B ) /\ A. x e. RR ( ( 0 < ( abs ` ( x - C ) ) /\ ( abs ` ( x - C ) ) < m ) -> ( abs ` ( ( ( ( B ` x ) - ( B ` C ) ) / ( x - C ) ) - D ) ) < k ) ) ) ) -> A. k e. RR ( 0 < k -> E. m e. RR ( ( 0 < m /\ ( ( C - m ) (,) ( C + m ) ) C_ dom ( ( dom B X. { E } ) oF x. B ) ) /\ A. x e. RR ( ( 0 < ( abs ` ( x - C ) ) /\ ( abs ` ( x - C ) ) < m ) -> ( abs ` ( ( ( ( ( ( dom B X. { E } ) oF x. B ) ` x ) - ( ( ( dom B X. { E } ) oF x. B ) ` C ) ) / ( x - C ) ) - ( E x. D ) ) ) < k ) ) ) ) $=
    ( cr cpw wcel wf wa cc0 cv clt wbr cmin co caddc cioo cdm wss cabs cfv cdiv wi wral wrex csn cxp cmul cof simpl id syl simpr jca stdlib.derivatives.derivative-scaled ) BIJZKZBICLZMZDIKZMZEIKZMZHIKZMZNFOZPQZNGOZPQZDVLRSZDVLTSZUASZCUBZUCZMZNAOZDRSZUDUEZPQZWBVLPQZMZVTCUEZDCUEZRSZWAUFSZERSZUDUEZVJPQZUGZAIUHZMZGIUIZUGZFIUHZMZWSVKVMVPVQHUJZUKZCULUMZSZUBUCMWEVTXCUEDXCUERSWAUFSHEULSRSUDUEVJPQUGAIUHMGIUIUGFIUHWSVIWRWSVGVHWSVEVFWSVCVDWSVAVBWSVIVAVIWRUNZVIVGVAVGVHUNZVGVEVAVEVFUNZVEVCVAVCVDUNZVCVAVAVAVBUNVAUOUPUPUPUPUPWSVIVBXDVIVGVBXEVGVEVBXFVEVCVBXGVAVBUQUPUPUPUPURWSVIVDXDVIVGVDXEVGVEVDXFVCVDUQUPUPUPURWSVIVFXDVIVGVFXEVEVFUQUPUPURWSVIVHXDVGVHUQUPURVIWRUQURABCDEFGHUSUP $.
$}
