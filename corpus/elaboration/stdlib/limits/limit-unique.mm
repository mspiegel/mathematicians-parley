$( stdlib/limits/limit-unique, elaborated from corpus/stdlib/limits.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/limits/limit-order.mm $]

${
  $d k m x $.
  $d A k m x $.
  $d B k m x $.
  $d C k m x $.
  $d D k m x $.
  $d E k m x $.
  stdlib.limits.limit-unique $p |- ( ( ( ( ( ( ( A e. ~P RR /\ B : A --> RR ) /\ C e. RR ) /\ D e. RR ) /\ E e. RR ) /\ A. k e. RR ( 0 < k -> E. m e. RR ( ( 0 < m /\ ( ( ( C - m ) (,) ( C + m ) ) \ { C } ) C_ dom B ) /\ A. x e. RR ( ( 0 < ( abs ` ( x - C ) ) /\ ( abs ` ( x - C ) ) < m ) -> ( abs ` ( ( B ` x ) - D ) ) < k ) ) ) ) /\ A. k e. RR ( 0 < k -> E. m e. RR ( ( 0 < m /\ ( ( ( C - m ) (,) ( C + m ) ) \ { C } ) C_ dom B ) /\ A. x e. RR ( ( 0 < ( abs ` ( x - C ) ) /\ ( abs ` ( x - C ) ) < m ) -> ( abs ` ( ( B ` x ) - E ) ) < k ) ) ) ) -> D = E ) $=
    ( cr cpw wcel wf wa cc0 cv clt wbr cmin co caddc cioo csn cdif cdm wss cabs cfv wi wral wrex wceq cle simpl id syl simpr jca stdlib.limits.limit-order wb letri3 syl2anc mpbird ) BIJZKZBICLZMZDIKZMZEIKZMZHIKZMZNFOZPQZNGOZPQZDVORSZDVOTSZUASZDUBZUCZCUDZUEZMZNAOZDRSZUFUGZPQZWGVOPQZMZWECUGZERSZUFUGZVMPQZUHZAIUIZMZGIUJZUHZFIUIZMZVNWDWJWKHRSZUFUGZVMPQZUHZAIUIZMZGIUJZUHZFIUIZMZEHUKZEHULQZHEULQZMZXKXMXNXKVHVKMZVIMZXJMZWTMXMXKXRWTXKXQXJXKXPVIXKVHVKXKVFVGXKVDVEXKXAVDXAXJUMZXAVLVDVLWTUMZVLVJVDVJVKUMZVJVHVDVHVIUMZVHVFVDVFVGUMZVFVDVDVDVEUMZVDUNZUOZUOZUOZUOZUOZUOZXKXAVEXSXAVLVEXTVLVJVEYAVJVHVEYBVHVFVEYCVDVEUPZUOZUOZUOZUOZUOZUQZXKXAVGXSXAVLVGXTVLVJVGYAVJVHVGYBVFVGUPZUOZUOZUOZUOZUQZXKXAVKXSXAVLVKXTVJVKUPZUOZUOZUQXKXAVIXSXAVLVIXTVLVJVIYAVHVIUPZUOZUOZUOZUQXAXJUPZUQXKXAWTXSVLWTUPZUOZUQABCDHFGEURUOXKXKXNXKXAXJXKVLWTXKVJVKXKVHVIUUDUUKUQUUGUQUUNUQUULUQABCDEFGHURUOUQXKVIVKXLXOUSUUKUUGEHUTVAVB $.
$}
