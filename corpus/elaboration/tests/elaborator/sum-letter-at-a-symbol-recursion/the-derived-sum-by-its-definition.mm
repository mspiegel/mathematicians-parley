$( tests/elaborator/sum-letter-at-a-symbol-recursion/the-derived-sum-by-its-definition, elaborated from tests/elaborator/sum-letter-at-a-symbol-recursion.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/definitions.mm $]

${
  $d a b d f' g h l p q r v w $.
  $d A a b d f' g h l p q r v w $.
  $d B a b d f' g h l p q r v w $.
  $d C a b d f' g h l p q r v w $.
  tests.elaborator.sum-letter-at-a-symbol-recursion.the-derived-sum-by-its-definition $p |- ( ( ( A : RR --> RR /\ B e. NN0 ) /\ C e. RR ) -> sum_ p e. ( 0 ... B ) ( ( frecs ( < , NN0 , ( q e. _V , r e. _V |-> if ( q = 0 , A , ( d e. { l e. RR | E. h e. RR A. w e. RR ( 0 < w -> E. v e. RR ( ( 0 < v /\ ( ( l - v ) (,) ( l + v ) ) C_ dom ( r ` ( q - 1 ) ) ) /\ A. b e. RR ( ( 0 < ( abs ` ( b - l ) ) /\ ( abs ` ( b - l ) ) < v ) -> ( abs ` ( ( ( ( ( r ` ( q - 1 ) ) ` b ) - ( ( r ` ( q - 1 ) ) ` l ) ) / ( b - l ) ) - h ) ) < w ) ) ) } |-> ( iota_ g e. RR A. w e. RR ( 0 < w -> E. v e. RR ( ( 0 < v /\ ( ( d - v ) (,) ( d + v ) ) C_ dom ( r ` ( q - 1 ) ) ) /\ A. b e. RR ( ( 0 < ( abs ` ( b - d ) ) /\ ( abs ` ( b - d ) ) < v ) -> ( abs ` ( ( ( ( ( r ` ( q - 1 ) ) ` b ) - ( ( r ` ( q - 1 ) ) ` d ) ) / ( b - d ) ) - g ) ) < w ) ) ) ) ) ) ) ) ` p ) ` C ) = sum_ a e. ( 0 ... B ) ( ( frecs ( < , NN0 , ( q e. _V , r e. _V |-> if ( q = 0 , A , ( d e. { l e. RR | E. h e. RR A. w e. RR ( 0 < w -> E. v e. RR ( ( 0 < v /\ ( ( l - v ) (,) ( l + v ) ) C_ dom ( r ` ( q - 1 ) ) ) /\ A. b e. RR ( ( 0 < ( abs ` ( b - l ) ) /\ ( abs ` ( b - l ) ) < v ) -> ( abs ` ( ( ( ( ( r ` ( q - 1 ) ) ` b ) - ( ( r ` ( q - 1 ) ) ` l ) ) / ( b - l ) ) - h ) ) < w ) ) ) } |-> ( iota_ g e. RR A. w e. RR ( 0 < w -> E. v e. RR ( ( 0 < v /\ ( ( d - v ) (,) ( d + v ) ) C_ dom ( r ` ( q - 1 ) ) ) /\ A. b e. RR ( ( 0 < ( abs ` ( b - d ) ) /\ ( abs ` ( b - d ) ) < v ) -> ( abs ` ( ( ( ( ( r ` ( q - 1 ) ) ` b ) - ( ( r ` ( q - 1 ) ) ` d ) ) / ( b - d ) ) - g ) ) < w ) ) ) ) ) ) ) ) ` a ) ` C ) ) $=
    ( cr wf cn0 wcel wa cc0 cfz co cv clt cvv wceq wbr cmin caddc cioo c1 cfv cdm wss cabs cdiv wi wral wrex crab crio cmpt cif cmpo cfrecs csu eqid a1i bnjvfm id fveq2d fveq1d cbvsumv eqtr4i eqtrd ) OOCPZDQRZSZEORZSZTDUAUBZEJUCZQUDIHUEUEIUCZTUFZCMTAUCZUDUGZTBUCZUDUGZNUCZWGUHUBZWIWGUIUBZUJUBZWCUKUHUBZHUCZULZUMZUNZSZTLUCZWIUHUBZUOULZUDUGZXAWGUDUGZSZWSWOULZWIWOULZUHUBZWTUPUBZGUCZUHUBZUOULZWEUDUGZUQZLOURZSZBOUSZUQZAOURZGOUSZNOUTZWFWHMUCZWGUHUBZYAWGUIUBZUJUBZWPUNZSZTWSYAUHUBZUOULZUDUGZYHWGUDUGZSZXEYAWOULZUHUBZYGUPUBZFUCZUHUBZUOULZWEUDUGZUQZLOURZSZBOUSZUQZAOURZFOVAZVBZVCZVDZVEZULZULZJVFZUULWAEKUCZUUIULZULZKVFZUULUULUFVTUULVGVHUULUUPUFVTUULWAEVIUCZUUIULZULZVIVFUUPWAUUKUUSJVIWBUUQUFZEUUJUURUUTWBUUQUUIUUTVJVKVLVMWAUUOUUSKVIUUMUUQUFZEUUNUURUVAUUMUUQUUIUVAVJVKVLVMVNVHVO $.
$}
