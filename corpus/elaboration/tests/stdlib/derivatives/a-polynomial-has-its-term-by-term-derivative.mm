$( tests/stdlib/derivatives/a-polynomial-has-its-term-by-term-derivative, elaborated from tests/stdlib/derivatives.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/derivatives/derivative-finite-sum.mm $]

${
  $d j k m p x $.
  $d A j k m p x $.
  $d B j k m p x $.
  $d C j k m p x $.
  $d D j k m p x $.
  $d E j k m p x $.
  $d F j k m p x $.
  tests.stdlib.derivatives.a-polynomial-has-its-term-by-term-derivative $p |- ( ( ( ( ( ( ( ( ( A e. ~P RR /\ B : NN0 --> RR ) /\ C e. NN0 ) /\ D : A --> RR ) /\ E e. RR ) /\ F e. RR ) /\ 0 < F ) /\ ( ( E - F ) (,) ( E + F ) ) C_ A ) /\ A. j e. A ( D ` j ) = sum_ p e. ( 0 ... ( C + 1 ) ) ( ( B ` p ) x. ( j ^ p ) ) ) -> A. k e. RR ( 0 < k -> E. m e. RR ( ( 0 < m /\ ( ( E - m ) (,) ( E + m ) ) C_ dom D ) /\ A. x e. RR ( ( 0 < ( abs ` ( x - E ) ) /\ ( abs ` ( x - E ) ) < m ) -> ( abs ` ( ( ( ( D ` x ) - ( D ` E ) ) / ( x - E ) ) - sum_ p e. ( 0 ... C ) ( ( ( p + 1 ) x. ( B ` ( p + 1 ) ) ) x. ( E ^ p ) ) ) ) < k ) ) ) ) $=
    ( cr cpw wcel cn0 wf wa cc0 clt wbr cmin co caddc cioo wss cv cfv c1 cfz cexp cmul csu wceq wral cdm cabs cdiv wi wrex simpl id syl simpr jca stdlib.derivatives.derivative-finite-sum ) BLMZNZOLCPZQZDONZQZBLEPZQZILNZQZJLNZQZRJSTZQZIJUAUBZIJUCUBZUDUBZBUEZQZFUFZEUGZRDUHUCUBZUIUBZKUFZCUGZWEWIUJUBZUKUBZKULZUMZFBUNZQZWPRGUFZSTRHUFZSTIWRUAUBIWRUCUBUDUBEUOUEQRAUFZIUAUBZUPUGZSTXAWRSTQWSEUGIEUGUAUBWTUQUBRDUIUBWIUHUCUBZXBCUGUKUBIWIUJUBUKUBKULUAUBUPUGWQSTURALUNQHLUSURGLUNWPWDWOWPVSWCWPVQVRWPVOVPWPVMVNWPVKVLWPVIVJWPVGVHWPWDVGWDWOUTZWDVSVGVSWCUTZVSVQVGVQVRUTZVQVOVGVOVPUTZVOVMVGVMVNUTZVMVKVGVKVLUTZVKVIVGVIVJUTZVIVGVGVGVHUTVGVAVBVBVBVBVBVBVBVBWPWDVHXCWDVSVHXDVSVQVHXEVQVOVHXFVOVMVHXGVMVKVHXHVKVIVHXIVGVHVCVBVBVBVBVBVBVBVDWPWDVJXCWDVSVJXDVSVQVJXEVQVOVJXFVOVMVJXGVMVKVJXHVIVJVCVBVBVBVBVBVBVDWPWDVLXCWDVSVLXDVSVQVLXEVQVOVLXFVOVMVLXGVKVLVCVBVBVBVBVBVDWPWDVNXCWDVSVNXDVSVQVNXEVQVOVNXFVMVNVCVBVBVBVBVDWPWDVPXCWDVSVPXDVSVQVPXEVOVPVCVBVBVBVDWPWDVRXCWDVSVRXDVQVRVCVBVBVDWPWDWCXCVSWCVCVBVDWDWOVCVDABCDEGHFIJKVEVB $.
$}
