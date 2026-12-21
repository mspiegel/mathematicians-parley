$( tests/stdlib/derivatives/a-differentiable-function-has-a-real-derivative, elaborated from tests/stdlib/derivatives.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/proved.mm $]
$[ stdlib/derivatives/derivative-real.mm $]

${
  $d c i j k m p x $.
  $d A c i j k m p x $.
  $d B c i j k m p x $.
  tests.stdlib.derivatives.a-differentiable-function-has-a-real-derivative $p |- ( ( ( A : RR --> RR /\ B e. RR ) /\ E. j e. RR A. k e. RR ( 0 < k -> E. m e. RR ( ( 0 < m /\ ( ( B - m ) (,) ( B + m ) ) C_ dom A ) /\ A. x e. RR ( ( 0 < ( abs ` ( x - B ) ) /\ ( abs ` ( x - B ) ) < m ) -> ( abs ` ( ( ( ( A ` x ) - ( A ` B ) ) / ( x - B ) ) - j ) ) < k ) ) ) ) -> ( ( ( p e. { c e. RR | E. j e. RR A. k e. RR ( 0 < k -> E. m e. RR ( ( 0 < m /\ ( ( c - m ) (,) ( c + m ) ) C_ dom A ) /\ A. x e. RR ( ( 0 < ( abs ` ( x - c ) ) /\ ( abs ` ( x - c ) ) < m ) -> ( abs ` ( ( ( ( A ` x ) - ( A ` c ) ) / ( x - c ) ) - j ) ) < k ) ) ) } |-> ( iota_ i e. RR A. k e. RR ( 0 < k -> E. m e. RR ( ( 0 < m /\ ( ( p - m ) (,) ( p + m ) ) C_ dom A ) /\ A. x e. RR ( ( 0 < ( abs ` ( x - p ) ) /\ ( abs ` ( x - p ) ) < m ) -> ( abs ` ( ( ( ( A ` x ) - ( A ` p ) ) / ( x - p ) ) - i ) ) < k ) ) ) ) ) ` B ) e. RR /\ A. k e. RR ( 0 < k -> E. m e. RR ( ( 0 < m /\ ( ( B - m ) (,) ( B + m ) ) C_ dom A ) /\ A. x e. RR ( ( 0 < ( abs ` ( x - B ) ) /\ ( abs ` ( x - B ) ) < m ) -> ( abs ` ( ( ( ( A ` x ) - ( A ` B ) ) / ( x - B ) ) - ( ( p e. { c e. RR | E. j e. RR A. k e. RR ( 0 < k -> E. m e. RR ( ( 0 < m /\ ( ( c - m ) (,) ( c + m ) ) C_ dom A ) /\ A. x e. RR ( ( 0 < ( abs ` ( x - c ) ) /\ ( abs ` ( x - c ) ) < m ) -> ( abs ` ( ( ( ( A ` x ) - ( A ` c ) ) / ( x - c ) ) - j ) ) < k ) ) ) } |-> ( iota_ i e. RR A. k e. RR ( 0 < k -> E. m e. RR ( ( 0 < m /\ ( ( p - m ) (,) ( p + m ) ) C_ dom A ) /\ A. x e. RR ( ( 0 < ( abs ` ( x - p ) ) /\ ( abs ` ( x - p ) ) < m ) -> ( abs ` ( ( ( ( A ` x ) - ( A ` p ) ) / ( x - p ) ) - i ) ) < k ) ) ) ) ) ` B ) ) ) < k ) ) ) ) ) $=
    ( cr wf wcel wa cc0 cv clt wbr cmin co caddc cioo cdm wss cabs cfv cdiv wi wral wrex cpw crab crio cmpt cvv reex a1i ssid jca gsspw syl simpl id simpr stdlib.derivatives.derivative-real ) JJBKZCJLZMZNFOZPQZNGOZPQZCVJRSZCVJTSZUASZBUBZUCZMZNAOZCRSZUDUEZPQZVTVJPQZMZVRBUEZCBUEZRSZVSUFSZEOZRSZUDUEZVHPQZUGZAJUHZMZGJUIZUGZFJUHZEJUIZMZJJUJZLZVEMZVFMZWRMCHVIVKIOZVJRSZXDVJTSZUASZVOUCZMZNVRXDRSZUDUEZPQZXKVJPQZMZWDXDBUEZRSZXJUFSZWHRSZUDUEZVHPQZUGZAJUHZMZGJUIZUGZFJUHZEJUIZIJUKZVIVKHOZVJRSZYIVJTSZUASZVOUCZMZNVRYIRSZUDUEZPQZYPVJPQZMZWDYIBUEZRSZYOUFSZDOZRSZUDUEZVHPQZUGZAJUHZMZGJUIZUGZFJUHZDJULZUMZUEZJLVIVQWCWGUUORSUDUEVHPQUGAJUHMGJUIUGFJUHMWSXCWRWSXBVFWSXAVEWSJUNLZJJUCZMXAWSUUPUUQUUPWSUOUPUUQWSJUQUPURJJUNUSUTWSVGVEVGWRVAZVGVEVEVEVFVAVEVBUTUTURWSVGVFUURVEVFVCUTURVGWRVCURAJBCDEFGHIVDUT $.
$}
