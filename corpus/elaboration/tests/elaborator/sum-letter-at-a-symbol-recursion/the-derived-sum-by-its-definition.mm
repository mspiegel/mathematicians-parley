$( tests/elaborator/sum-letter-at-a-symbol-recursion/the-derived-sum-by-its-definition, elaborated from tests/elaborator/sum-letter-at-a-symbol-recursion.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  $d a b d g h h' l p q r v w $.
  $d A a b d g h h' l p q r v w $.
  $d B a b d g h h' l p q r v w $.
  $d C a b d g h h' l p q r v w $.
  tests.elaborator.sum-letter-at-a-symbol-recursion.the-derived-sum-by-its-definition $p |- ( ( ( A : RR --> RR /\ B e. NN0 ) /\ C e. RR ) -> sum_ p e. ( 0 ... B ) ( ( frecs ( < , NN0 , ( q e. _V , r e. _V |-> if ( q = 0 , A , ( d e. { l e. RR | E. h e. RR A. w e. RR ( 0 < w -> E. v e. RR ( ( 0 < v /\ ( ( l - v ) (,) ( l + v ) ) C_ dom ( r ` ( q - 1 ) ) ) /\ A. b e. RR ( ( 0 < ( abs ` ( b - l ) ) /\ ( abs ` ( b - l ) ) < v ) -> ( abs ` ( ( ( ( ( r ` ( q - 1 ) ) ` b ) - ( ( r ` ( q - 1 ) ) ` l ) ) / ( b - l ) ) - h ) ) < w ) ) ) } |-> ( iota_ g e. RR A. w e. RR ( 0 < w -> E. v e. RR ( ( 0 < v /\ ( ( d - v ) (,) ( d + v ) ) C_ dom ( r ` ( q - 1 ) ) ) /\ A. b e. RR ( ( 0 < ( abs ` ( b - d ) ) /\ ( abs ` ( b - d ) ) < v ) -> ( abs ` ( ( ( ( ( r ` ( q - 1 ) ) ` b ) - ( ( r ` ( q - 1 ) ) ` d ) ) / ( b - d ) ) - g ) ) < w ) ) ) ) ) ) ) ) ` p ) ` C ) = sum_ a e. ( 0 ... B ) ( ( frecs ( < , NN0 , ( q e. _V , r e. _V |-> if ( q = 0 , A , ( d e. { l e. RR | E. h e. RR A. w e. RR ( 0 < w -> E. v e. RR ( ( 0 < v /\ ( ( l - v ) (,) ( l + v ) ) C_ dom ( r ` ( q - 1 ) ) ) /\ A. b e. RR ( ( 0 < ( abs ` ( b - l ) ) /\ ( abs ` ( b - l ) ) < v ) -> ( abs ` ( ( ( ( ( r ` ( q - 1 ) ) ` b ) - ( ( r ` ( q - 1 ) ) ` l ) ) / ( b - l ) ) - h ) ) < w ) ) ) } |-> ( iota_ g e. RR A. w e. RR ( 0 < w -> E. v e. RR ( ( 0 < v /\ ( ( d - v ) (,) ( d + v ) ) C_ dom ( r ` ( q - 1 ) ) ) /\ A. b e. RR ( ( 0 < ( abs ` ( b - d ) ) /\ ( abs ` ( b - d ) ) < v ) -> ( abs ` ( ( ( ( ( r ` ( q - 1 ) ) ` b ) - ( ( r ` ( q - 1 ) ) ` d ) ) / ( b - d ) ) - g ) ) < w ) ) ) ) ) ) ) ) ` a ) ` C ) ) $=
    ( cr wf cn0 wcel wa cc0 cfz co cv clt cvv wceq wbr cmin caddc cioo c1 cfv cdm wss cabs cdiv wi wral wrex crab crio cmpt cif cmpo cfrecs csu eqid a1i bnjvhm id fveq2d fveq1d cbvsumv eqtr4i eqtrd ) OOCPZDQRZSZEORZSZTDUAUBZEJUCZQUDIHUEUEIUCZTUFZCMTAUCZUDUGZTBUCZUDUGZNUCZWGUHUBZWIWGUIUBZUJUBZWCUKUHUBZHUCZULZUMZUNZSZTLUCZWIUHUBZUOULZUDUGZXAWGUDUGZSZWSWOULZWIWOULZUHUBZWTUPUBZGUCZUHUBZUOULZWEUDUGZUQZLOURZSZBOUSZUQZAOURZGOUSZNOUTZWFWHMUCZWGUHUBZYAWGUIUBZUJUBZWPUNZSZTWSYAUHUBZUOULZUDUGZYHWGUDUGZSZXEYAWOULZUHUBZYGUPUBZFUCZUHUBZUOULZWEUDUGZUQZLOURZSZBOUSZUQZAOURZFOVAZVBZVCZVDZVEZULZULZJVFZUULWAEKUCZUUIULZULZKVFZUULUULUFVTUULVGVHUULUUPUFVTUULWAEVIUCZUUIULZULZVIVFUUPWAUUKUUSJVIWBUUQUFZEUUJUURUUTWBUUQUUIUUTVJVKVLVMWAUUOUUSKVIUUMUUQUFZEUUNUURUVAUUMUUQUUIUVAVJVKVLVMVNVHVO $.
$}
