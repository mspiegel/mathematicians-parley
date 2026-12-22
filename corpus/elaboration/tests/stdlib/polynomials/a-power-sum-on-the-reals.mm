$( tests/stdlib/polynomials/a-power-sum-on-the-reals, elaborated from tests/stdlib/polynomials.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/polynomials/power-sum-on-the-reals.mm $]

${
  $d c i j k m p q r x $.
  $d A c i j k m p q r x $.
  $d B c i j k m p q r x $.
  $d C c i j k m p q r x $.
  tests.stdlib.polynomials.a-power-sum-on-the-reals $p |- ( ( ( ( A : NN0 --> RR /\ B e. NN0 ) /\ C : RR --> RR ) /\ A. p e. RR ( C ` p ) = sum_ q e. ( 0 ... ( B + 1 ) ) ( ( A ` q ) x. ( p ^ q ) ) ) -> ( ( r e. { c e. RR | E. j e. RR A. k e. RR ( 0 < k -> E. m e. RR ( ( 0 < m /\ ( ( c - m ) (,) ( c + m ) ) C_ dom C ) /\ A. x e. RR ( ( 0 < ( abs ` ( x - c ) ) /\ ( abs ` ( x - c ) ) < m ) -> ( abs ` ( ( ( ( C ` x ) - ( C ` c ) ) / ( x - c ) ) - j ) ) < k ) ) ) } |-> ( iota_ i e. RR A. k e. RR ( 0 < k -> E. m e. RR ( ( 0 < m /\ ( ( r - m ) (,) ( r + m ) ) C_ dom C ) /\ A. x e. RR ( ( 0 < ( abs ` ( x - r ) ) /\ ( abs ` ( x - r ) ) < m ) -> ( abs ` ( ( ( ( C ` x ) - ( C ` r ) ) / ( x - r ) ) - i ) ) < k ) ) ) ) ) ` 2 ) = sum_ q e. ( 0 ... B ) ( ( ( q + 1 ) x. ( A ` ( q + 1 ) ) ) x. ( 2 ^ q ) ) ) $=
    ( cn0 cr wf wcel wa cv cfv cc0 c1 caddc co cfz cexp cmul csu wceq wral clt wbr cmin cioo cdm wss cabs cdiv wi wrex crab crio cmpt c2 simpl id syl simpr jca stdlib.polynomials.power-sum-on-the-reals simprd 2re a1i fveq2d oveq1d oveq2d sumeq2dv eqeq12d rspcv mpd ) MNBOZCMPZQZNNDOZQZKRZDSZTCUAUBUCZUDUCZJRZBSZWEWIUEUCZUFUCZJUGZUHZKNUIZQZWEITGRZUJUKZTHRZUJUKZLRZWSULUCZXAWSUBUCZUMUCZDUNZUOZQZTARZXAULUCZUPSZUJUKZXJWSUJUKZQZXHDSZXADSZULUCZXIUQUCZFRZULUCZUPSZWQUJUKZURZANUIZQZHNUSZURZGNUIZFNUSZLNUTZWRWTIRZWSULUCZYJWSUBUCZUMUCZXEUOZQZTXHYJULUCZUPSZUJUKZYQWSUJUKZQZXNYJDSZULUCZYPUQUCZERZULUCZUPSZWQUJUKZURZANUIZQZHNUSZURZGNUIZENVAZVBZSZTCUDUCZWIUAUBUCZUURBSZUFUCZWKUFUCZJUGZUHZKNUIZVCUUOSZUUQUUTVCWIUEUCZUFUCZJUGZUHZWPYHLNUIZUVDWPWPUVJUVDQWPWDWOWPWBWCWPVTWAWPWDVTWDWOVDZWDWBVTWBWCVDZWBVTVTVTWAVDVTVEVFVFVFWPWDWAUVKWDWBWAUVLVTWAVGVFVFVHWPWDWCUVKWBWCVGVFVHWDWOVGVHABCDEFGHIJKLVIVFVJWPVCNPZUVDUVIURUVMWPVKVLUVCUVIKVCNWEVCUHZUUPUVEUVBUVHUVNWEVCUUOUVNVEZVMUVNUUQUVAUVGJUVNWIUUQPZQZWKUVFUUTUFUVQWEVCWIUEUVQUVNUVNUVNUVPVDUVOVFVNVOVPVQVRVFVS $.
$}
