$( tests/stdlib/continuity/continuous-on-a-smaller-set, elaborated from tests/stdlib/continuity.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/continuity/continuous-on-part.mm $]

${
  $d c k m x $.
  $d A c k m x $.
  $d B c k m x $.
  $d C c k m x $.
  tests.stdlib.continuity.continuous-on-a-smaller-set $p |- ( ( ( ( A e. ~P RR /\ B e. ~P A ) /\ C : A --> RR ) /\ ( A C_ dom C /\ A. c e. A A. k e. RR ( 0 < k -> E. m e. RR ( 0 < m /\ A. x e. A ( ( abs ` ( x - c ) ) < m -> ( abs ` ( ( C ` x ) - ( C ` c ) ) ) < k ) ) ) ) ) -> ( B C_ dom C /\ A. c e. B A. k e. RR ( 0 < k -> E. m e. RR ( 0 < m /\ A. x e. B ( ( abs ` ( x - c ) ) < m -> ( abs ` ( ( C ` x ) - ( C ` c ) ) ) < k ) ) ) ) ) $=
    ( cr cpw wcel wa wf cdm wss cc0 cv clt wbr cmin co cabs cfv wi wral wrex simpl id syl simpr jca stdlib.continuity.continuous-on-part ) BHIZJZCBIZJZKZBHDLZKZBDMZNZOEPZQRZOFPZQRZAPZGPZSTZUAUBZVCQRZVEDUBZVFDUBZSTZUAUBZVAQRZUCZABUDZKZFHUEZUCZEHUDZGBUDZKZKZWCCUSNVBVDVOACUDKFHUEUCEHUDGCUDKWCURWBWCUPUQWCUMUOWCURUMURWBUFZURUPUMUPUQUFZUPUMUMUMUOUFUMUGUHUHUHWCURUOWDURUPUOWEUMUOUIUHUHUJWCURUQWDUPUQUIUHUJURWBUIUJABCDEFGUKUH $.
$}
