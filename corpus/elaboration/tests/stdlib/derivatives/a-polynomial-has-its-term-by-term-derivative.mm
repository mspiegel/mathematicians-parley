$( tests/stdlib/derivatives/a-polynomial-has-its-term-by-term-derivative, elaborated from tests/stdlib/derivatives.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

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
