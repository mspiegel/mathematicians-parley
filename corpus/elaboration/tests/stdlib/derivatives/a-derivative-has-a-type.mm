$( tests/stdlib/derivatives/a-derivative-has-a-type, elaborated from tests/stdlib/derivatives.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/derivatives/derivative-type.mm $]

${
  $d c i j k m p x $.
  $d A c i j k m p x $.
  $d B c i j k m p x $.
  tests.stdlib.derivatives.a-derivative-has-a-type $p |- ( ( ( A e. ~P RR /\ B : A --> RR ) /\ A. c e. A E. j e. RR A. k e. RR ( 0 < k -> E. m e. RR ( ( 0 < m /\ ( ( c - m ) (,) ( c + m ) ) C_ dom B ) /\ A. x e. RR ( ( 0 < ( abs ` ( x - c ) ) /\ ( abs ` ( x - c ) ) < m ) -> ( abs ` ( ( ( ( B ` x ) - ( B ` c ) ) / ( x - c ) ) - j ) ) < k ) ) ) ) -> ( p e. { c e. RR | E. j e. RR A. k e. RR ( 0 < k -> E. m e. RR ( ( 0 < m /\ ( ( c - m ) (,) ( c + m ) ) C_ dom B ) /\ A. x e. RR ( ( 0 < ( abs ` ( x - c ) ) /\ ( abs ` ( x - c ) ) < m ) -> ( abs ` ( ( ( ( B ` x ) - ( B ` c ) ) / ( x - c ) ) - j ) ) < k ) ) ) } |-> ( iota_ i e. RR A. k e. RR ( 0 < k -> E. m e. RR ( ( 0 < m /\ ( ( p - m ) (,) ( p + m ) ) C_ dom B ) /\ A. x e. RR ( ( 0 < ( abs ` ( x - p ) ) /\ ( abs ` ( x - p ) ) < m ) -> ( abs ` ( ( ( ( B ` x ) - ( B ` p ) ) / ( x - p ) ) - i ) ) < k ) ) ) ) ) : A --> RR ) $=
    ( cr cpw wcel wf wa cc0 cv clt wbr cmin co caddc cioo cdm wss cabs cfv cdiv wi wral wrex crab crio cmpt simpl id syl simpr jca stdlib.derivatives.derivative-type ) BJKZLZBJCMZNZOFPZQRZOGPZQRZIPZVFSTZVHVFUATZUBTZCUCZUDZNZOAPZVHSTZUEUFZQRZVQVFQRZNZVOCUFZVHCUFZSTZVPUGTZEPZSTZUEUFZVDQRZUHZAJUIZNZGJUJZUHZFJUIZEJUJZIBUIZNZWQBJHWOIJUKVEVGHPZVFSTWRVFUATUBTVLUDNOVOWRSTZUEUFZQRWTVFQRNWAWRCUFSTWSUGTDPSTUEUFVDQRUHAJUINGJUJUHFJUIDJULUMMWQVCWPWQVAVBWQVCVAVCWPUNZVCVAVAVAVBUNVAUOUPUPWQVCVBXAVAVBUQUPURVCWPUQURABCDEFGHIUSUP $.
$}
