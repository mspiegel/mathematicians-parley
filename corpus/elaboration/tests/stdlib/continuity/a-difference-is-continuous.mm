$( tests/stdlib/continuity/a-difference-is-continuous, elaborated from tests/stdlib/continuity.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/continuity/continuous-difference.mm $]

${
  $d c k m x $.
  $d A c k m x $.
  $d B c k m x $.
  $d C c k m x $.
  tests.stdlib.continuity.a-difference-is-continuous $p |- ( ( ( ( ( A e. ~P RR /\ B : A --> RR ) /\ C : A --> RR ) /\ ( A C_ dom B /\ A. c e. A A. k e. RR ( 0 < k -> E. m e. RR ( 0 < m /\ A. x e. A ( ( abs ` ( x - c ) ) < m -> ( abs ` ( ( B ` x ) - ( B ` c ) ) ) < k ) ) ) ) ) /\ ( A C_ dom C /\ A. c e. A A. k e. RR ( 0 < k -> E. m e. RR ( 0 < m /\ A. x e. A ( ( abs ` ( x - c ) ) < m -> ( abs ` ( ( C ` x ) - ( C ` c ) ) ) < k ) ) ) ) ) -> ( A C_ dom ( B oF - C ) /\ A. c e. A A. k e. RR ( 0 < k -> E. m e. RR ( 0 < m /\ A. x e. A ( ( abs ` ( x - c ) ) < m -> ( abs ` ( ( ( B oF - C ) ` x ) - ( ( B oF - C ) ` c ) ) ) < k ) ) ) ) ) $=
    ( cr cpw wcel wf wa cdm wss cc0 cv clt wbr cmin co cabs cfv wi wral wrex cof simpl id syl simpr jca stdlib.continuity.continuous-difference ) BHIZJZBHCKZLZBHDKZLZBCMZNZOEPZQRZOFPZQRZAPZGPZSTZUAUBZVCQRZVECUBZVFCUBZSTZUAUBZVAQRZUCZABUDZLZFHUEZUCZEHUDZGBUDZLZLZBDMZNZVBVDVIVEDUBZVFDUBZSTZUAUBZVAQRZUCZABUDZLZFHUEZUCZEHUDZGBUDZLZLZWSBCDSUFZTZMNVBVDVIVEXAUBVFXAUBSTUAUBVAQRUCABUDLFHUEUCEHUDGBUDLWSWCWRWSURWBWSUPUQWSUNUOWSWCUNWCWRUGZWCURUNURWBUGZURUPUNUPUQUGZUPUNUNUNUOUGUNUHUIUIUIUIWSWCUOXBWCURUOXCURUPUOXDUNUOUJUIUIUIUKWSWCUQXBWCURUQXCUPUQUJUIUIUKWSWCWBXBURWBUJUIUKWCWRUJUKABCDEFGULUI $.
$}
