$( tests/elaborator/a-sum-of-functions-on-one-set/a-sum-with-a-function-on-the-line-with-derivative-zero, elaborated from tests/elaborator/a-sum-of-functions-on-one-set.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/derivatives/derivative-plus-linear.mm $]

${
  $d j k m x $.
  $d A j k m x $.
  $d B j k m x $.
  $d C j k m x $.
  $d D j k m x $.
  $d E j k m x $.
  tests.elaborator.a-sum-of-functions-on-one-set.a-sum-with-a-function-on-the-line-with-derivative-zero $p |- ( ( ( ( ( ( ( ( A e. ~P RR /\ B : A --> RR ) /\ C : RR --> RR ) /\ D e. A ) /\ E e. RR ) /\ A. k e. RR ( 0 < k -> E. m e. RR ( ( 0 < m /\ ( ( D - m ) (,) ( D + m ) ) C_ dom ( B oF + C ) ) /\ A. x e. RR ( ( 0 < ( abs ` ( x - D ) ) /\ ( abs ` ( x - D ) ) < m ) -> ( abs ` ( ( ( ( ( B oF + C ) ` x ) - ( ( B oF + C ) ` D ) ) / ( x - D ) ) - 0 ) ) < k ) ) ) ) /\ A. j e. A ( B ` j ) = ( ( ( B oF + C ) ` j ) + ( E x. j ) ) ) /\ ( B oF + C ) : A --> RR ) -> A. k e. RR ( 0 < k -> E. m e. RR ( ( 0 < m /\ ( ( D - m ) (,) ( D + m ) ) C_ dom B ) /\ A. x e. RR ( ( 0 < ( abs ` ( x - D ) ) /\ ( abs ` ( x - D ) ) < m ) -> ( abs ` ( ( ( ( B ` x ) - ( B ` D ) ) / ( x - D ) ) - ( 0 + E ) ) ) < k ) ) ) ) $=
    ( cr cpw wcel wf wa cc0 cv clt wbr cmin co caddc cioo cof cdm wss cabs cfv cdiv wi wral wrex cmul wceq simpl id syl simpr jca 0re a1i stdlib.derivatives.derivative-plus-linear ) BJKZLZBJCMZNZJJDMZNZEBLZNZIJLZNZOGPZQRZOHPZQRZEVNSTZEVNUATZUBTZCDUAUCZTZUDZUEZNZOAPZESTZUFUGZQRZWFVNQRZNZWDVTUGZEVTUGZSTZWEUHTZOSTZUFUGZVLQRZUIZAJUJZNZHJUKZUIZGJUJZNZFPZCUGZXDVTUGZIXDULTZUATZUMZFBUJZNZBJVTMZNZVCXLNZVDNZVHNZOJLZNZVJNZXJNZXBNVMVOVRCUDUENWIWDCUGECUGSTWEUHTOIUATSTUFUGVLQRUIAJUJNHJUKUIGJUJXMXTXBXMXSXJXMXRVJXMXPXQXMXOVHXMXNVDXMVCXLXMXKVCXKXLUNZXKXCVCXCXJUNZXCVKVCVKXBUNZVKVIVCVIVJUNZVIVGVCVGVHUNZVGVEVCVEVFUNZVEVCVCVCVDUNVCUOUPUPUPUPUPUPUPXKXLUQURXMXKVDYAXKXCVDYBXCVKVDYCVKVIVDYDVIVGVDYEVGVEVDYFVCVDUQUPUPUPUPUPUPURXMXKVHYAXKXCVHYBXCVKVHYCVKVIVHYDVGVHUQUPUPUPUPURXQXMUSUTURXMXKVJYAXKXCVJYBXCVKVJYCVIVJUQUPUPUPURXMXKXJYAXCXJUQUPURXMXKXBYAXKXCXBYBVKXBUQUPUPURABVTCEFGHOIVAUP $.
$}
