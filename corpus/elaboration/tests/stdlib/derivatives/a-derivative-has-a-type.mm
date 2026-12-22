$( tests/stdlib/derivatives/a-derivative-has-a-type, elaborated from tests/stdlib/derivatives.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/derivatives/derivative-type.mm $]

${
  $d c i j k m p x $.
  $d A c i j k m p x $.
  $d B c i j k m p x $.
  tests.stdlib.derivatives.a-derivative-has-a-type $p |- ( ( ( A e. ~P RR /\ B : A --> RR ) /\ A. c e. A E. j e. RR A. k e. RR ( 0 < k -> E. m e. RR ( ( 0 < m /\ ( ( c - m ) (,) ( c + m ) ) C_ dom B ) /\ A. x e. RR ( ( 0 < ( abs ` ( x - c ) ) /\ ( abs ` ( x - c ) ) < m ) -> ( abs ` ( ( ( ( B ` x ) - ( B ` c ) ) / ( x - c ) ) - j ) ) < k ) ) ) ) -> ( p e. { c e. RR | E. j e. RR A. k e. RR ( 0 < k -> E. m e. RR ( ( 0 < m /\ ( ( c - m ) (,) ( c + m ) ) C_ dom B ) /\ A. x e. RR ( ( 0 < ( abs ` ( x - c ) ) /\ ( abs ` ( x - c ) ) < m ) -> ( abs ` ( ( ( ( B ` x ) - ( B ` c ) ) / ( x - c ) ) - j ) ) < k ) ) ) } |-> ( iota_ i e. RR A. k e. RR ( 0 < k -> E. m e. RR ( ( 0 < m /\ ( ( p - m ) (,) ( p + m ) ) C_ dom B ) /\ A. x e. RR ( ( 0 < ( abs ` ( x - p ) ) /\ ( abs ` ( x - p ) ) < m ) -> ( abs ` ( ( ( ( B ` x ) - ( B ` p ) ) / ( x - p ) ) - i ) ) < k ) ) ) ) ) : A --> RR ) $=
    ( cr cpw wcel wf wa cc0 cv clt wbr cmin co caddc cioo cdm wss cabs cfv cdiv wi wral wrex crab crio cmpt simpl id syl simpr jca stdlib.derivatives.derivative-type ) BJKZLZBJCMZNZOFPZQRZOGPZQRZIPZVFSTZVHVFUATZUBTZCUCZUDZNZOAPZVHSTZUEUFZQRZVQVFQRZNZVOCUFZVHCUFZSTZVPUGTZEPZSTZUEUFZVDQRZUHZAJUIZNZGJUJZUHZFJUIZEJUJZIBUIZNZWQBJHWOIJUKVEVGHPZVFSTWRVFUATUBTVLUDNOVOWRSTZUEUFZQRWTVFQRNWAWRCUFSTWSUGTDPSTUEUFVDQRUHAJUINGJUJUHFJUIDJULUMMWQVCWPWQVAVBWQVCVAVCWPUNZVCVAVAVAVBUNVAUOUPUPWQVCVBXAVAVBUQUPURVCWPUQURABCDEFGHIUSUP $.
$}
