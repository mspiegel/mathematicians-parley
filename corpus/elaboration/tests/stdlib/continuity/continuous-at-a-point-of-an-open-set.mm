$( tests/stdlib/continuity/continuous-at-a-point-of-an-open-set, elaborated from tests/stdlib/continuity.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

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
