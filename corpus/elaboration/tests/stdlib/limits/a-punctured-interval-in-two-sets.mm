$( tests/stdlib/limits/a-punctured-interval-in-two-sets, elaborated from tests/stdlib/limits.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/limits/punctured-interval-in-both.mm $]

${
  tests.stdlib.limits.a-punctured-interval-in-two-sets $p |- ( ( ( ( ( A e. ~P RR /\ B e. ~P RR ) /\ C e. RR ) /\ ( ( ( C - 1 ) (,) ( C + 1 ) ) \ { C } ) C_ A ) /\ ( ( ( C - 2 ) (,) ( C + 2 ) ) \ { C } ) C_ B ) -> ( ( ( C - if ( 1 <_ 2 , 1 , 2 ) ) (,) ( C + if ( 1 <_ 2 , 1 , 2 ) ) ) \ { C } ) C_ ( A i^i B ) ) $=
    ( cr cpw wcel wa c1 cmin co caddc cioo csn cdif wss c2 cle wbr cif cin simpl id syl simpr jca 1re a1i 2re stdlib.limits.punctured-interval-in-both ) ADEZFZBUJFZGZCDFZGZCHIJZCHKJZLJZCMZNZAOZGZCPIJZCPKJZLJZUSNZBOZGZUOHDFZGZPDFZGZVAGZVGGCHPQRZHPSZIJCVOKJLJUSNABTOVHVMVGVHVLVAVHVJVKVHUOVIVHUMUNVHUKULVHVBUKVBVGUAZVBUOUKUOVAUAZUOUMUKUMUNUAZUMUKUKUKULUAUKUBUCUCUCUCVHVBULVPVBUOULVQUOUMULVRUKULUDUCUCUCUEVHVBUNVPVBUOUNVQUMUNUDUCUCUEVIVHUFUGUEVKVHUHUGUEVHVBVAVPUOVAUDUCUEVBVGUDUEABCHPUIUC $.
$}
