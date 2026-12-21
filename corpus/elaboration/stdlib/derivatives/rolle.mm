$( stdlib/derivatives/rolle, elaborated from corpus/stdlib/derivatives.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/proved.mm $]
$[ stdlib/derivatives/rolle-on-part.mm $]

${
  $d c j k m p x $.
  $d A c j k m p x $.
  $d B c j k m p x $.
  $d C c j k m p x $.
  stdlib.derivatives.rolle $p |- ( ( ( ( ( ( ( A e. RR /\ B e. RR ) /\ A < B ) /\ C : ( A [,] B ) --> RR ) /\ ( ( A [,] B ) C_ dom C /\ A. c e. ( A [,] B ) A. k e. RR ( 0 < k -> E. m e. RR ( 0 < m /\ A. x e. ( A [,] B ) ( ( abs ` ( x - c ) ) < m -> ( abs ` ( ( C ` x ) - ( C ` c ) ) ) < k ) ) ) ) ) /\ A. c e. ( A (,) B ) E. j e. RR A. k e. RR ( 0 < k -> E. m e. RR ( ( 0 < m /\ ( ( c - m ) (,) ( c + m ) ) C_ dom C ) /\ A. x e. RR ( ( 0 < ( abs ` ( x - c ) ) /\ ( abs ` ( x - c ) ) < m ) -> ( abs ` ( ( ( ( C ` x ) - ( C ` c ) ) / ( x - c ) ) - j ) ) < k ) ) ) ) /\ ( C ` A ) = ( C ` B ) ) -> E. p e. ( A (,) B ) A. k e. RR ( 0 < k -> E. m e. RR ( ( 0 < m /\ ( ( p - m ) (,) ( p + m ) ) C_ dom C ) /\ A. x e. RR ( ( 0 < ( abs ` ( x - p ) ) /\ ( abs ` ( x - p ) ) < m ) -> ( abs ` ( ( ( ( C ` x ) - ( C ` p ) ) / ( x - p ) ) - 0 ) ) < k ) ) ) ) $=
    ( cr wcel wa clt wbr cicc co wf cdm wss cc0 cv cmin cabs cfv wi wral wrex caddc cioo cdiv wceq cpw cvv reex a1i simpl id syl simpr jca iccssre gsspw ssid stdlib.derivatives.rolle-on-part ) BJKZCJKZLZBCMNZLZBCOPZJDQZLZVJDRZSZTFUAZMNZTGUAZMNZAUAZIUAZUBPZUCUDZVQMNZVSDUDZVTDUDZUBPZUCUDZVOMNZUEZAVJUFZLZGJUGZUEZFJUFZIVJUFZLZLZVPVRVTVQUBPZVTVQUHPZUIPZVMSZLZTWBMNZWCLZWFWAUJPZEUAZUBPZUCUDZVOMNZUEZAJUFZLZGJUGZUEZFJUFZEJUGZIBCUIPZUFZLZBDUDZCDUDZUKZLZVJJULZKZVELZVFLZVHLZVJVJSZLZVKLZWPLZXRLZYBLVPVRHUAZVQUBPYNVQUHPUIPVMSLTVSYNUBPZUCUDZMNYPVQMNLWDYNDUDUBPYOUJPTUBPUCUDVOMNUEAJUFLGJUGUEFJUFHXQUGYCYMYBYCYLXRYCYKWPYCYJVKYCYHYIYCYGVHYCYFVFYCYEVEYCJUMKZVJJSZLYEYCYQYRYQYCUNUOYCVGYRYCVEVFYCXSVEXSYBUPZXSWQVEWQXRUPZWQVLVEVLWPUPZVLVIVEVIVKUPZVIVGVEVGVHUPZVGVEVEVEVFUPZVEUQZURZURZURZURZURZURZYCXSVFYSXSWQVFYTWQVLVFUUAVLVIVFUUBVIVGVFUUCVEVFUSZURZURZURZURZURZUTBCVAURUTVJJUMVBURUUKUTUUQUTYCXSVHYSXSWQVHYTWQVLVHUUAVLVIVHUUBVGVHUSURURURURUTYIYCVJVCUOUTYCXSVKYSXSWQVKYTWQVLVKUUAVIVKUSURURURUTYCXSWPYSXSWQWPYTVLWPUSURURUTYCXSXRYSWQXRUSURUTXSYBUSUTAVJBCDEFGHIVDUR $.
$}
