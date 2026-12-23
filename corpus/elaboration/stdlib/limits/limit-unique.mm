$( stdlib/limits/limit-unique, elaborated from corpus/stdlib/limits.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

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
