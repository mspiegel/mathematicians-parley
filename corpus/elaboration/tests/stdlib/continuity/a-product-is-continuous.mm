$( tests/stdlib/continuity/a-product-is-continuous, elaborated from tests/stdlib/continuity.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/continuity/continuous-product.mm $]

${
  $d c k m x $.
  $d A c k m x $.
  $d B c k m x $.
  $d C c k m x $.
  tests.stdlib.continuity.a-product-is-continuous $p |- ( ( ( ( ( A e. ~P RR /\ B : A --> RR ) /\ C : A --> RR ) /\ ( A C_ dom B /\ A. c e. A A. k e. RR ( 0 < k -> E. m e. RR ( 0 < m /\ A. x e. A ( ( abs ` ( x - c ) ) < m -> ( abs ` ( ( B ` x ) - ( B ` c ) ) ) < k ) ) ) ) ) /\ ( A C_ dom C /\ A. c e. A A. k e. RR ( 0 < k -> E. m e. RR ( 0 < m /\ A. x e. A ( ( abs ` ( x - c ) ) < m -> ( abs ` ( ( C ` x ) - ( C ` c ) ) ) < k ) ) ) ) ) -> ( A C_ dom ( B oF x. C ) /\ A. c e. A A. k e. RR ( 0 < k -> E. m e. RR ( 0 < m /\ A. x e. A ( ( abs ` ( x - c ) ) < m -> ( abs ` ( ( ( B oF x. C ) ` x ) - ( ( B oF x. C ) ` c ) ) ) < k ) ) ) ) ) $=
    ( cr cpw wcel wf wa cdm wss cc0 cv clt wbr cmin co cabs cfv wi wral wrex cmul cof simpl id syl simpr jca stdlib.continuity.continuous-product ) BHIZJZBHCKZLZBHDKZLZBCMZNZOEPZQRZOFPZQRZAPZGPZSTZUAUBZVDQRZVFCUBZVGCUBZSTZUAUBZVBQRZUCZABUDZLZFHUEZUCZEHUDZGBUDZLZLZBDMZNZVCVEVJVFDUBZVGDUBZSTZUAUBZVBQRZUCZABUDZLZFHUEZUCZEHUDZGBUDZLZLZWTBCDUFUGZTZMNVCVEVJVFXBUBVGXBUBSTUAUBVBQRUCABUDLFHUEUCEHUDGBUDLWTWDWSWTUSWCWTUQURWTUOUPWTWDUOWDWSUHZWDUSUOUSWCUHZUSUQUOUQURUHZUQUOUOUOUPUHUOUIUJUJUJUJWTWDUPXCWDUSUPXDUSUQUPXEUOUPUKUJUJUJULWTWDURXCWDUSURXDUQURUKUJUJULWTWDWCXCUSWCUKUJULWDWSUKULABCDEFGUMUJ $.
$}
