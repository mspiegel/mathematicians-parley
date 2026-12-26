$( tests/elaborator/a-derivative-typed/a-derivative-typed, elaborated from tests/elaborator/a-derivative-typed.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  $d c i j k m p x $.
  $d A c i j k m p x $.
  tests.elaborator.a-derivative-typed.a-derivative-typed $p |- ( ( A : RR --> RR /\ ( p e. { c e. RR | E. j e. RR A. k e. RR ( 0 < k -> E. m e. RR ( ( 0 < m /\ ( ( c - m ) (,) ( c + m ) ) C_ dom A ) /\ A. x e. RR ( ( 0 < ( abs ` ( x - c ) ) /\ ( abs ` ( x - c ) ) < m ) -> ( abs ` ( ( ( ( A ` x ) - ( A ` c ) ) / ( x - c ) ) - j ) ) < k ) ) ) } |-> ( iota_ i e. RR A. k e. RR ( 0 < k -> E. m e. RR ( ( 0 < m /\ ( ( p - m ) (,) ( p + m ) ) C_ dom A ) /\ A. x e. RR ( ( 0 < ( abs ` ( x - p ) ) /\ ( abs ` ( x - p ) ) < m ) -> ( abs ` ( ( ( ( A ` x ) - ( A ` p ) ) / ( x - p ) ) - i ) ) < k ) ) ) ) ) : RR --> RR ) -> ( p e. { c e. RR | E. j e. RR A. k e. RR ( 0 < k -> E. m e. RR ( ( 0 < m /\ ( ( c - m ) (,) ( c + m ) ) C_ dom A ) /\ A. x e. RR ( ( 0 < ( abs ` ( x - c ) ) /\ ( abs ` ( x - c ) ) < m ) -> ( abs ` ( ( ( ( A ` x ) - ( A ` c ) ) / ( x - c ) ) - j ) ) < k ) ) ) } |-> ( iota_ i e. RR A. k e. RR ( 0 < k -> E. m e. RR ( ( 0 < m /\ ( ( p - m ) (,) ( p + m ) ) C_ dom A ) /\ A. x e. RR ( ( 0 < ( abs ` ( x - p ) ) /\ ( abs ` ( x - p ) ) < m ) -> ( abs ` ( ( ( ( A ` x ) - ( A ` p ) ) / ( x - p ) ) - i ) ) < k ) ) ) ) ) : RR --> RR ) $=
    ( cr wf cc0 cv clt wbr cmin co caddc cioo cdm wss wa cabs cfv cdiv wi wral wrex crab crio cmpt simpr ) IIBJIIGKELZMNZKFLZMNZHLZUNOPUPUNQPRPBSZTUAKALZUPOPZUBUCZMNUTUNMNUAURBUCZUPBUCOPUSUDPDLOPUBUCULMNUEAIUFUAFIUGUEEIUFDIUGHIUHUMUOGLZUNOPVBUNQPRPUQTUAKURVBOPZUBUCZMNVDUNMNUAVAVBBUCOPVCUDPCLOPUBUCULMNUEAIUFUAFIUGUEEIUFCIUIUJJUK $.
$}
