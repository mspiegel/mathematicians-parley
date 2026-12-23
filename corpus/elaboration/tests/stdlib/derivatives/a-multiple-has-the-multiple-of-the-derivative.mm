$( tests/stdlib/derivatives/a-multiple-has-the-multiple-of-the-derivative, elaborated from tests/stdlib/derivatives.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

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
