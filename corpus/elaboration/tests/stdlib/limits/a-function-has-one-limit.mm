$( tests/stdlib/limits/a-function-has-one-limit, elaborated from tests/stdlib/limits.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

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
