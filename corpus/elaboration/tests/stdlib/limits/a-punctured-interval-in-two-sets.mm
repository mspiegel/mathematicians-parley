$( tests/stdlib/limits/a-punctured-interval-in-two-sets, elaborated from tests/stdlib/limits.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/limits/punctured-interval-in-both.mm $]

${
  tests.stdlib.limits.a-punctured-interval-in-two-sets $p |- ( ( ( ( ( A e. ~P RR /\ B e. ~P RR ) /\ C e. RR ) /\ ( ( ( C - 1 ) (,) ( C + 1 ) ) \ { C } ) C_ A ) /\ ( ( ( C - 2 ) (,) ( C + 2 ) ) \ { C } ) C_ B ) -> ( ( ( C - if ( 1 <_ 2 , 1 , 2 ) ) (,) ( C + if ( 1 <_ 2 , 1 , 2 ) ) ) \ { C } ) C_ ( A i^i B ) ) $=
    ( cr cpw wcel wa c1 cmin co caddc cioo csn cdif wss c2 cle wbr cif cin simpl id syl simpr jca 1re a1i 2re stdlib.limits.punctured-interval-in-both ) ADEZFZBUJFZGZCDFZGZCHIJZCHKJZLJZCMZNZAOZGZCPIJZCPKJZLJZUSNZBOZGZUOHDFZGZPDFZGZVAGZVGGCHPQRZHPSZIJCVOKJLJUSNABTOVHVMVGVHVLVAVHVJVKVHUOVIVHUMUNVHUKULVHVBUKVBVGUAZVBUOUKUOVAUAZUOUMUKUMUNUAZUMUKUKUKULUAUKUBUCUCUCUCVHVBULVPVBUOULVQUOUMULVRUKULUDUCUCUCUEVHVBUNVPVBUOUNVQUMUNUDUCUCUEVIVHUFUGUEVKVHUHUGUEVHVBVAVPUOVAUDUCUEVBVGUDUEABCHPUIUC $.
$}
