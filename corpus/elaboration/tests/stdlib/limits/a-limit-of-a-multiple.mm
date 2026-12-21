$( tests/stdlib/limits/a-limit-of-a-multiple, elaborated from tests/stdlib/limits.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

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
