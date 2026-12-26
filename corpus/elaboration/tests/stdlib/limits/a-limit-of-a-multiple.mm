$( tests/stdlib/limits/a-limit-of-a-multiple, elaborated from tests/stdlib/limits.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/proved.mm $]
$[ stdlib/limits/limit-scaled.mm $]

${
  $d k m x $.
  $d A k m x $.
  $d B k m x $.
  $d C k m x $.
  tests.stdlib.limits.a-limit-of-a-multiple $p |- ( ( ( ( A : RR --> RR /\ B e. RR ) /\ C e. RR ) /\ A. k e. RR ( 0 < k -> E. m e. RR ( ( 0 < m /\ ( ( ( B - m ) (,) ( B + m ) ) \ { B } ) C_ dom A ) /\ A. x e. RR ( ( 0 < ( abs ` ( x - B ) ) /\ ( abs ` ( x - B ) ) < m ) -> ( abs ` ( ( A ` x ) - C ) ) < k ) ) ) ) -> A. k e. RR ( 0 < k -> E. m e. RR ( ( 0 < m /\ ( ( ( B - m ) (,) ( B + m ) ) \ { B } ) C_ dom ( ( dom A X. { 3 } ) oF x. A ) ) /\ A. x e. RR ( ( 0 < ( abs ` ( x - B ) ) /\ ( abs ` ( x - B ) ) < m ) -> ( abs ` ( ( ( ( dom A X. { 3 } ) oF x. A ) ` x ) - ( 3 x. C ) ) ) < k ) ) ) ) $=
    ( cr wf wcel wa cc0 cv clt wbr cmin co caddc cioo csn cdif cdm wss cabs cfv wi wral wrex cpw c3 cxp cmul cof cvv reex a1i ssid jca gsspw syl simpl id simpr 3re stdlib.limits.limit-scaled ) GGBHZCGIZJZDGIZJZKELZMNZKFLZMNZCVLOPZCVLQPZRPZCSZTZBUAZUBZJZKALZCOPZUCUDZMNZWDVLMNZJZWBBUDZDOPZUCUDZVJMNZUEZAGUFZJZFGUGZUEZEGUFZJZGGUHZIZVEJZVFJZVHJZUIGIZJZWQJVKVMVRVSUISZUJZBUKULZPZUAUBJWGWBXIUDUIDUKPOPUCUDVJMNUEAGUFJFGUGUEEGUFWRXEWQWRXCXDWRXBVHWRXAVFWRWTVEWRGUMIZGGUBZJWTWRXJXKXJWRUNUOXKWRGUPUOUQGGUMURUSWRVIVEVIWQUTZVIVGVEVGVHUTZVGVEVEVEVFUTVEVAUSUSUSUQWRVIVFXLVIVGVFXMVEVFVBUSUSUQWRVIVHXLVGVHVBUSUQXDWRVCUOUQVIWQVBUQAGBCDEFUIVDUS $.
$}
