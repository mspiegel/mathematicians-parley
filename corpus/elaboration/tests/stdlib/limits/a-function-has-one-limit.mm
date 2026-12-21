$( tests/stdlib/limits/a-function-has-one-limit, elaborated from tests/stdlib/limits.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/proved.mm $]
$[ stdlib/limits/limit-unique.mm $]

${
  $d k m x $.
  $d A k m x $.
  $d B k m x $.
  $d C k m x $.
  $d D k m x $.
  tests.stdlib.limits.a-function-has-one-limit $p |- ( ( ( ( ( ( A : RR --> RR /\ B e. RR ) /\ C e. RR ) /\ D e. RR ) /\ A. k e. RR ( 0 < k -> E. m e. RR ( ( 0 < m /\ ( ( ( B - m ) (,) ( B + m ) ) \ { B } ) C_ dom A ) /\ A. x e. RR ( ( 0 < ( abs ` ( x - B ) ) /\ ( abs ` ( x - B ) ) < m ) -> ( abs ` ( ( A ` x ) - C ) ) < k ) ) ) ) /\ A. k e. RR ( 0 < k -> E. m e. RR ( ( 0 < m /\ ( ( ( B - m ) (,) ( B + m ) ) \ { B } ) C_ dom A ) /\ A. x e. RR ( ( 0 < ( abs ` ( x - B ) ) /\ ( abs ` ( x - B ) ) < m ) -> ( abs ` ( ( A ` x ) - D ) ) < k ) ) ) ) -> C = D ) $=
    ( cr wf wcel wa cc0 cv clt wbr cmin co caddc cioo csn cdif cdm wss cabs cfv wi wral wrex cpw wceq cvv reex a1i ssid jca gsspw syl simpl id simpr stdlib.limits.limit-unique ) HHBIZCHJZKZDHJZKZEHJZKZLFMZNOZLGMZNOZCVKPQZCVKRQZSQZCTZUAZBUBZUCZKZLAMZCPQZUDUEZNOZWCVKNOZKZWABUEZDPQZUDUEZVINOZUFZAHUGZKZGHUHZUFZFHUGZKZVJVTWFWGEPQZUDUEZVINOZUFZAHUGZKZGHUHZUFZFHUGZKZHHUIZJZVBKZVCKZVEKZVGKZWPKZXFKDEUJXGXNXFXGXMWPXGXLVGXGXKVEXGXJVCXGXIVBXGHUKJZHHUCZKXIXGXOXPXOXGULUMXPXGHUNUMUOHHUKUPUQXGWQVBWQXFURZWQVHVBVHWPURZVHVFVBVFVGURZVFVDVBVDVEURZVDVBVBVBVCURVBUSUQUQUQUQUQUOXGWQVCXQWQVHVCXRVHVFVCXSVFVDVCXTVBVCUTUQUQUQUQUOXGWQVEXQWQVHVEXRVHVFVEXSVDVEUTUQUQUQUOXGWQVGXQWQVHVGXRVFVGUTUQUQUOXGWQWPXQVHWPUTUQUOWQXFUTUOAHBCDFGEVAUQ $.
$}
