$( tests/elaborator/a-phrase-whose-slots-commute/near-or-between-cited-either-way, elaborated from tests/elaborator/a-phrase-whose-slots-commute.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ tests/elaborator/a-phrase-whose-slots-commute/near-or-between-either-way.mm $]

${
  tests.elaborator.a-phrase-whose-slots-commute.near-or-between-cited-either-way $p |- ( ( ( ( A e. CC /\ B e. CC ) /\ C e. CC ) /\ ( ( B =/= C /\ ( ( A - C ) / ( B - C ) ) e. RR /\ ( ( A - C ) / ( B - C ) ) < 0 ) \/ ( abs ` ( B - C ) ) = ( abs ` ( C - A ) ) ) ) -> ( ( A =/= C /\ ( ( B - C ) / ( A - C ) ) e. RR /\ ( ( B - C ) / ( A - C ) ) < 0 ) \/ ( abs ` ( A - C ) ) = ( abs ` ( C - B ) ) ) ) $=
    ( cc wcel wa wne cmin co cdiv cr cc0 clt wbr w3a cabs cfv wceq wo simpl simpr syl id jca tests.elaborator.a-phrase-whose-slots-commute.near-or-between-either-way ) ADEZBDEZFZCDEZFZBCGZACHIZBCHIZJIZKEZUNLMNZOZUMPQZCAHIZPQZRZSZFZUGUFFZUIFZVBFACGUMULJIZKEVFLMNOULPQCBHIPQRSVCVEVBVCVDUIVCUGUFVCUJUGUJVBTZUJUHUGUHUITZUFUGUAUBUBVCUJUFVGUJUHUFVHUHUFUFUFUGTUFUCUBUBUBUDVCUJUIVGUHUIUAUBUDUJVBUAUDBACUEUB $.
$}
