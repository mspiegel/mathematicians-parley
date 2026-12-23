$( tests/stdlib/derivatives/differentiable-on-a-smaller-set, elaborated from tests/stdlib/derivatives.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/derivatives/differentiable-on-part.mm $]

${
  $d c j k m x $.
  $d A c j k m x $.
  $d B c j k m x $.
  $d C c j k m x $.
  $d D c j k m x $.
  tests.stdlib.derivatives.differentiable-on-a-smaller-set $p |- ( ( ( ( ( A e. ~P RR /\ B : A --> RR ) /\ C e. ~P A ) /\ D e. ~P C ) /\ A. c e. C E. j e. RR A. k e. RR ( 0 < k -> E. m e. RR ( ( 0 < m /\ ( ( c - m ) (,) ( c + m ) ) C_ dom B ) /\ A. x e. RR ( ( 0 < ( abs ` ( x - c ) ) /\ ( abs ` ( x - c ) ) < m ) -> ( abs ` ( ( ( ( B ` x ) - ( B ` c ) ) / ( x - c ) ) - j ) ) < k ) ) ) ) -> A. c e. D E. j e. RR A. k e. RR ( 0 < k -> E. m e. RR ( ( 0 < m /\ ( ( c - m ) (,) ( c + m ) ) C_ dom B ) /\ A. x e. RR ( ( 0 < ( abs ` ( x - c ) ) /\ ( abs ` ( x - c ) ) < m ) -> ( abs ` ( ( ( ( B ` x ) - ( B ` c ) ) / ( x - c ) ) - j ) ) < k ) ) ) ) $=
    ( cr cpw wcel wf wa cc0 cv clt wbr cmin co caddc cioo cdm wss cabs cfv cdiv wi wral wrex simpl id syl simpr jca stdlib.derivatives.differentiable-on-part ) BJKZLZBJCMZNZDBKZLZNZEDKZLZNZOGPZQRZOHPZQRZIPZVISTZVKVIUATZUBTZCUCZUDZNZOAPZVKSTZUEUFZQRZVTVIQRZNZVRCUFZVKCUFZSTZVSUGTZFPZSTZUEUFZVGQRZUHZAJUIZNZHJUJZUHZGJUIZFJUJZIDUIZNZWTWRIEUIWTVFWSWTVCVEWTUTVBWTURUSWTVFURVFWSUKZVFVCURVCVEUKZVCUTURUTVBUKZUTURURURUSUKURULUMUMUMUMWTVFUSXAVFVCUSXBVCUTUSXCURUSUNUMUMUMUOWTVFVBXAVFVCVBXBUTVBUNUMUMUOWTVFVEXAVCVEUNUMUOVFWSUNUOABCDEFGHIUPUM $.
$}
