$( tests/elaborator/an-nth-derivative/an-nth-derivative-applied, elaborated from tests/elaborator/an-nth-derivative.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/definitions.mm $]

${
  $d d g h l o p q v w $.
  $d A d g h l o p q v w $.
  $d B d g h l o p q v w $.
  $d C d g h l o p q v w $.
  tests.elaborator.an-nth-derivative.an-nth-derivative-applied $p |- ( ( ( ( A : RR --> RR /\ B e. NN ) /\ C e. RR ) /\ ( ( frecs ( < , NN0 , ( p e. _V , q e. _V |-> if ( p = 0 , A , ( v e. { o e. RR | E. g e. RR A. h e. RR ( 0 < h -> E. w e. RR ( ( 0 < w /\ ( ( o - w ) (,) ( o + w ) ) C_ dom ( q ` ( p - 1 ) ) ) /\ A. d e. RR ( ( 0 < ( abs ` ( d - o ) ) /\ ( abs ` ( d - o ) ) < w ) -> ( abs ` ( ( ( ( ( q ` ( p - 1 ) ) ` d ) - ( ( q ` ( p - 1 ) ) ` o ) ) / ( d - o ) ) - g ) ) < h ) ) ) } |-> ( iota_ l e. RR A. h e. RR ( 0 < h -> E. w e. RR ( ( 0 < w /\ ( ( v - w ) (,) ( v + w ) ) C_ dom ( q ` ( p - 1 ) ) ) /\ A. d e. RR ( ( 0 < ( abs ` ( d - v ) ) /\ ( abs ` ( d - v ) ) < w ) -> ( abs ` ( ( ( ( ( q ` ( p - 1 ) ) ` d ) - ( ( q ` ( p - 1 ) ) ` v ) ) / ( d - v ) ) - l ) ) < h ) ) ) ) ) ) ) ) ` B ) ` C ) = 0 ) -> ( ( frecs ( < , NN0 , ( p e. _V , q e. _V |-> if ( p = 0 , A , ( v e. { o e. RR | E. g e. RR A. h e. RR ( 0 < h -> E. w e. RR ( ( 0 < w /\ ( ( o - w ) (,) ( o + w ) ) C_ dom ( q ` ( p - 1 ) ) ) /\ A. d e. RR ( ( 0 < ( abs ` ( d - o ) ) /\ ( abs ` ( d - o ) ) < w ) -> ( abs ` ( ( ( ( ( q ` ( p - 1 ) ) ` d ) - ( ( q ` ( p - 1 ) ) ` o ) ) / ( d - o ) ) - g ) ) < h ) ) ) } |-> ( iota_ l e. RR A. h e. RR ( 0 < h -> E. w e. RR ( ( 0 < w /\ ( ( v - w ) (,) ( v + w ) ) C_ dom ( q ` ( p - 1 ) ) ) /\ A. d e. RR ( ( 0 < ( abs ` ( d - v ) ) /\ ( abs ` ( d - v ) ) < w ) -> ( abs ` ( ( ( ( ( q ` ( p - 1 ) ) ` d ) - ( ( q ` ( p - 1 ) ) ` v ) ) / ( d - v ) ) - l ) ) < h ) ) ) ) ) ) ) ) ` B ) ` C ) = 0 ) $=
    ( cr wf cn wcel wa cn0 clt cvv cv cc0 wceq wbr cmin co caddc cioo c1 cfv cdm wss cabs cdiv wi wral wrex crab crio cmpt cif cmpo cfrecs simpr ) MMCNDOPQEMPQEDRSJITTJUAZUBUCCBUBGUAZSUDZUBAUAZSUDZHUAZVHUEUFVJVHUGUFUHUFVEUIUEUFZIUAZUJZUKZULQUBKUAZVJUEUFZUMUJZSUDVQVHSUDQVOVMUJZVJVMUJUEUFVPUNUFFUAUEUFUMUJVFSUDUOKMUPQAMUQUOGMUPFMUQHMURVGVIBUAZVHUEUFVSVHUGUFUHUFVNULQUBVOVSUEUFZUMUJZSUDWAVHSUDQVRVSVMUJUEUFVTUNUFLUAUEUFUMUJVFSUDUOKMUPQAMUQUOGMUPLMUSUTVAVBVCUJUJUBUCVD $.
$}
