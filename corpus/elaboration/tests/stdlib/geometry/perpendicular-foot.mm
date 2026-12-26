$( tests/stdlib/geometry/perpendicular-foot, elaborated from tests/stdlib/geometry.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/geometry/perpendicular-foot.mm $]

${
  $d A m $.
  $d B m $.
  $d C m $.
  tests.stdlib.geometry.perpendicular-foot $p |- ( ( ( ( A e. CC /\ B e. CC ) /\ C e. CC ) /\ ( ( ( -. A = B /\ -. B = C ) /\ -. A = C ) /\ -. ( ( C - A ) / ( B - A ) ) e. RR ) ) -> E. m e. CC ( ( ( ( B = C \/ ( ( m - B ) / ( C - B ) ) e. RR ) /\ -. A = m ) /\ ( -. m = B -> ( abs ` ( ( A - m ) ang ( B - m ) ) ) = ( ( ; 9 0 x. _pi ) / ; ; 1 8 0 ) ) ) /\ ( -. m = C -> ( abs ` ( ( A - m ) ang ( C - m ) ) ) = ( ( ; 9 0 x. _pi ) / ; ; 1 8 0 ) ) ) ) $=
    ( cc wcel wa wceq wn cmin co cdiv cr cv wo cang cabs cfv c9 cc0 cdc cpi cmul c1 c8 wi wrex simpl id syl simpr jca stdlib.geometry.perpendicular-foot ) AEFZBEFZGZCEFZGZABHZIZBCHZIZGZACHZIZGZCAJKZBAJKZLKZMFZIZGZGZVMVADNZBJKCBJKLKMFOAVNHIGVNBHIAVNJKZBVNJKPKQRSTUAZUBUCKZUDUEUAZTUAZLKZHUFGVNCHIVOCVNJKPKQRVTHUFGDEUGVMURVLVMUPUQVMUNUOVMURUNURVLUHZURUPUNUPUQUHZUPUNUNUNUOUHUNUIUJUJUJVMURUOWAURUPUOWBUNUOUKUJUJULVMURUQWAUPUQUKUJULURVLUKULABCDUMUJ $.
$}
