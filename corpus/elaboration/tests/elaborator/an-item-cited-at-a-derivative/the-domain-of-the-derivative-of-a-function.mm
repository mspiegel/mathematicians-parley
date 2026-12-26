$( tests/elaborator/an-item-cited-at-a-derivative/the-domain-of-the-derivative-of-a-function, elaborated from tests/elaborator/an-item-cited-at-a-derivative.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/derivatives/derivative-function.mm $]

${
  $d c i j k m p t x $.
  $d A c i j k m p t x $.
  $d B c i j k m p t x $.
  tests.elaborator.an-item-cited-at-a-derivative.the-domain-of-the-derivative-of-a-function $p |- ( ( A e. ~P RR /\ B : A --> RR ) -> dom ( p e. { c e. RR | E. j e. RR A. k e. RR ( 0 < k -> E. m e. RR ( ( 0 < m /\ ( ( c - m ) (,) ( c + m ) ) C_ dom B ) /\ A. x e. RR ( ( 0 < ( abs ` ( x - c ) ) /\ ( abs ` ( x - c ) ) < m ) -> ( abs ` ( ( ( ( B ` x ) - ( B ` c ) ) / ( x - c ) ) - j ) ) < k ) ) ) } |-> ( iota_ i e. RR A. k e. RR ( 0 < k -> E. m e. RR ( ( 0 < m /\ ( ( p - m ) (,) ( p + m ) ) C_ dom B ) /\ A. x e. RR ( ( 0 < ( abs ` ( x - p ) ) /\ ( abs ` ( x - p ) ) < m ) -> ( abs ` ( ( ( ( B ` x ) - ( B ` p ) ) / ( x - p ) ) - i ) ) < k ) ) ) ) ) = { t e. RR | E. j e. RR A. k e. RR ( 0 < k -> E. m e. RR ( ( 0 < m /\ ( ( t - m ) (,) ( t + m ) ) C_ dom B ) /\ A. x e. RR ( ( 0 < ( abs ` ( x - t ) ) /\ ( abs ` ( x - t ) ) < m ) -> ( abs ` ( ( ( ( B ` x ) - ( B ` t ) ) / ( x - t ) ) - j ) ) < k ) ) ) } ) $=
    ( cr cpw wcel wf wa cc0 cv clt wbr cmin co caddc cioo cdm wss cabs cfv cdiv wi wral wrex crab crio cmpt wceq simpl id syl simpr jca stdlib.derivatives.derivative-function fdm ) CKLZMZCKDNZOZPGQZRSZPHQZRSZBQZVITUAZVKVIUBUAZUCUAZDUDZUEZOZPAQZVKTUAZUFUGZRSZVTVIRSZOZVRDUGZVKDUGZTUAZVSUHUAZFQZTUAZUFUGZVGRSZUIZAKUJZOZHKUKZUIZGKUJZFKUKZBKULZKIVHVJJQZVITUAZWTVIUBUAZUCUAZVOUEZOZPVRWTTUAZUFUGZRSZXGVIRSZOZWDWTDUGZTUAZXFUHUAZWHTUAZUFUGZVGRSZUIZAKUJZOZHKUKZUIZGKUJZFKUKZJKULZVHVJIQZVITUAZYEVIUBUAZUCUAZVOUEZOZPVRYETUAZUFUGZRSZYLVIRSZOZWDYEDUGZTUAZYKUHUAZEQZTUAZUFUGZVGRSZUIZAKUJZOZHKUKZUIZGKUJZEKUMZUNZNZUUJUDWSUOVFVFUUKVFVDVEVFVDVDVDVEUPVDUQURVDVEUSUTABCDEFGHIJVAURWSKUUJVBUR $.
$}
