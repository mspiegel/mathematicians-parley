$( tests/stdlib/continuity/continuous-at-a-point-of-an-open-set, elaborated from tests/stdlib/continuity.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/continuity/continuous-at-from-on.mm $]

${
  $d c k m x $.
  $d A c k m x $.
  $d B c k m x $.
  $d C c k m x $.
  $d D c k m x $.
  tests.stdlib.continuity.continuous-at-a-point-of-an-open-set $p |- ( ( ( ( ( ( A e. ~P RR /\ B : A --> RR ) /\ C e. ~P A ) /\ ( C C_ RR /\ A. x e. C E. m e. RR ( 0 < m /\ ( ( x - m ) (,) ( x + m ) ) C_ C ) ) ) /\ ( C C_ dom B /\ A. c e. C A. k e. RR ( 0 < k -> E. m e. RR ( 0 < m /\ A. x e. C ( ( abs ` ( x - c ) ) < m -> ( abs ` ( ( B ` x ) - ( B ` c ) ) ) < k ) ) ) ) ) /\ D e. C ) -> ( D e. dom B /\ A. k e. RR ( 0 < k -> E. m e. RR ( ( 0 < m /\ ( ( ( D - m ) (,) ( D + m ) ) \ { D } ) C_ dom B ) /\ A. x e. RR ( ( 0 < ( abs ` ( x - D ) ) /\ ( abs ` ( x - D ) ) < m ) -> ( abs ` ( ( B ` x ) - ( B ` D ) ) ) < k ) ) ) ) ) $=
    ( cr cpw wcel wf wa wss cc0 cv clt wbr cmin co caddc cioo wrex wral cdm cabs cfv wi csn cdif simpl id syl simpr jca stdlib.continuity.continuous-at-from-on ) BIJZKZBICLZMZDBJZKZMZDINZOGPZQRZAPZVESTZVGVEUATZUBTZDNZMZGIUCZADUDZMZMZDCUEZNZOFPZQRZVFVGHPZSTZUFUGZVEQRZVGCUGZWACUGZSTZUFUGZVSQRZUHZADUDZMZGIUCZUHZFIUDZHDUDZMZMZEDKZMZWTEVQKVTVFEVESTEVEUATUBTEUIUJVQNMOVGESTZUFUGZQRXBVEQRMWEECUGSTUFUGVSQRUHAIUDMGIUCUHFIUDMWTWRWSWTVPWQWTVCVOWTUTVBWTURUSWTWRURWRWSUKZWRVPURVPWQUKZVPVCURVCVOUKZVCUTURUTVBUKZUTURURURUSUKURULUMUMUMUMUMWTWRUSXCWRVPUSXDVPVCUSXEVCUTUSXFURUSUNUMUMUMUMUOWTWRVBXCWRVPVBXDVPVCVBXEUTVBUNUMUMUMUOWTWRVOXCWRVPVOXDVCVOUNUMUMUOWTWRWQXCVPWQUNUMUOWRWSUNUOABCDEFGHUPUM $.
$}
