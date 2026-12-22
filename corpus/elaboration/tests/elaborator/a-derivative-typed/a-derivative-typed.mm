$( tests/elaborator/a-derivative-typed/a-derivative-typed, elaborated from tests/elaborator/a-derivative-typed.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/definitions.mm $]

${
  $d c i j k m p x $.
  $d A c i j k m p x $.
  tests.elaborator.a-derivative-typed.a-derivative-typed $p |- ( ( A : RR --> RR /\ ( p e. { c e. RR | E. j e. RR A. k e. RR ( 0 < k -> E. m e. RR ( ( 0 < m /\ ( ( c - m ) (,) ( c + m ) ) C_ dom A ) /\ A. x e. RR ( ( 0 < ( abs ` ( x - c ) ) /\ ( abs ` ( x - c ) ) < m ) -> ( abs ` ( ( ( ( A ` x ) - ( A ` c ) ) / ( x - c ) ) - j ) ) < k ) ) ) } |-> ( iota_ i e. RR A. k e. RR ( 0 < k -> E. m e. RR ( ( 0 < m /\ ( ( p - m ) (,) ( p + m ) ) C_ dom A ) /\ A. x e. RR ( ( 0 < ( abs ` ( x - p ) ) /\ ( abs ` ( x - p ) ) < m ) -> ( abs ` ( ( ( ( A ` x ) - ( A ` p ) ) / ( x - p ) ) - i ) ) < k ) ) ) ) ) : RR --> RR ) -> ( p e. { c e. RR | E. j e. RR A. k e. RR ( 0 < k -> E. m e. RR ( ( 0 < m /\ ( ( c - m ) (,) ( c + m ) ) C_ dom A ) /\ A. x e. RR ( ( 0 < ( abs ` ( x - c ) ) /\ ( abs ` ( x - c ) ) < m ) -> ( abs ` ( ( ( ( A ` x ) - ( A ` c ) ) / ( x - c ) ) - j ) ) < k ) ) ) } |-> ( iota_ i e. RR A. k e. RR ( 0 < k -> E. m e. RR ( ( 0 < m /\ ( ( p - m ) (,) ( p + m ) ) C_ dom A ) /\ A. x e. RR ( ( 0 < ( abs ` ( x - p ) ) /\ ( abs ` ( x - p ) ) < m ) -> ( abs ` ( ( ( ( A ` x ) - ( A ` p ) ) / ( x - p ) ) - i ) ) < k ) ) ) ) ) : RR --> RR ) $=
    ( cr wf cc0 cv clt wbr cmin co caddc cioo cdm wss wa cabs cfv cdiv wi wral wrex crab crio cmpt simpr ) IIBJIIGKELZMNZKFLZMNZHLZUNOPUPUNQPRPBSZTUAKALZUPOPZUBUCZMNUTUNMNUAURBUCZUPBUCOPUSUDPDLOPUBUCULMNUEAIUFUAFIUGUEEIUFDIUGHIUHUMUOGLZUNOPVBUNQPRPUQTUAKURVBOPZUBUCZMNVDUNMNUAVAVBBUCOPVCUDPCLOPUBUCULMNUEAIUFUAFIUGUEEIUFCIUIUJJUK $.
$}
