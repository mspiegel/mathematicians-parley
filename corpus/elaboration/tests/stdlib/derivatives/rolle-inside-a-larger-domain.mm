$( tests/stdlib/derivatives/rolle-inside-a-larger-domain, elaborated from tests/stdlib/derivatives.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/proved.mm $]
$[ stdlib/derivatives/rolle-on-part.mm $]

${
  $d c j k m p x $.
  $d A c j k m p x $.
  $d B c j k m p x $.
  $d C c j k m p x $.
  tests.stdlib.derivatives.rolle-inside-a-larger-domain $p |- ( ( ( ( ( ( ( A e. RR /\ B e. RR ) /\ A < B ) /\ C : RR --> RR ) /\ ( ( A [,] B ) C_ dom C /\ A. c e. ( A [,] B ) A. k e. RR ( 0 < k -> E. m e. RR ( 0 < m /\ A. x e. ( A [,] B ) ( ( abs ` ( x - c ) ) < m -> ( abs ` ( ( C ` x ) - ( C ` c ) ) ) < k ) ) ) ) ) /\ A. c e. ( A (,) B ) E. j e. RR A. k e. RR ( 0 < k -> E. m e. RR ( ( 0 < m /\ ( ( c - m ) (,) ( c + m ) ) C_ dom C ) /\ A. x e. RR ( ( 0 < ( abs ` ( x - c ) ) /\ ( abs ` ( x - c ) ) < m ) -> ( abs ` ( ( ( ( C ` x ) - ( C ` c ) ) / ( x - c ) ) - j ) ) < k ) ) ) ) /\ ( C ` A ) = ( C ` B ) ) -> E. p e. ( A (,) B ) A. k e. RR ( 0 < k -> E. m e. RR ( ( 0 < m /\ ( ( p - m ) (,) ( p + m ) ) C_ dom C ) /\ A. x e. RR ( ( 0 < ( abs ` ( x - p ) ) /\ ( abs ` ( x - p ) ) < m ) -> ( abs ` ( ( ( ( C ` x ) - ( C ` p ) ) / ( x - p ) ) - 0 ) ) < k ) ) ) ) $=
    ( cr wcel wa clt wbr wf cicc co cdm wss cc0 cv cmin cabs cfv wi wral wrex caddc cioo cdiv wceq cpw cvv reex a1i ssid jca gsspw syl simpl id simpr iccssre stdlib.derivatives.rolle-on-part ) BJKZCJKZLZBCMNZLZJJDOZLZBCPQZDRZSZTFUAZMNZTGUAZMNZAUAZIUAZUBQZUCUDZVQMNZVSDUDZVTDUDZUBQZUCUDZVOMNZUEZAVLUFZLZGJUGZUEZFJUFZIVLUFZLZLZVPVRVTVQUBQZVTVQUHQZUIQZVMSZLZTWBMNZWCLZWFWAUJQZEUAZUBQZUCUDZVOMNZUEZAJUFZLZGJUGZUEZFJUFZEJUGZIBCUIQZUFZLZBDUDZCDUDZUKZLZJJULZKZVELZVFLZVHLZVLJSZLZVJLZWPLZXRLZYBLVPVRHUAZVQUBQYNVQUHQUIQVMSLTVSYNUBQZUCUDZMNYPVQMNLWDYNDUDUBQYOUJQTUBQUCUDVOMNUEAJUFLGJUGUEFJUFHXQUGYCYMYBYCYLXRYCYKWPYCYJVJYCYHYIYCYGVHYCYFVFYCYEVEYCJUMKZJJSZLYEYCYQYRYQYCUNUOYRYCJUPUOUQJJUMURUSYCXSVEXSYBUTZXSWQVEWQXRUTZWQVKVEVKWPUTZVKVIVEVIVJUTZVIVGVEVGVHUTZVGVEVEVEVFUTZVEVAZUSZUSZUSZUSZUSZUSZUQYCXSVFYSXSWQVFYTWQVKVFUUAVKVIVFUUBVIVGVFUUCVEVFVBZUSZUSZUSZUSZUSZUQYCXSVHYSXSWQVHYTWQVKVHUUAVKVIVHUUBVGVHVBUSUSUSUSUQYCVGYIYCVEVFUUKUUQUQBCVCUSUQYCXSVJYSXSWQVJYTWQVKVJUUAVIVJVBUSUSUSUQYCXSWPYSXSWQWPYTVKWPVBUSUSUQYCXSXRYSWQXRVBUSUQXSYBVBUQAJBCDEFGHIVDUS $.
$}
