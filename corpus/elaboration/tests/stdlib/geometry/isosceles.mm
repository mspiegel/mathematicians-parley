$( tests/stdlib/geometry/isosceles, elaborated from tests/stdlib/geometry.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.stdlib.geometry.isosceles $p |- ( ( ( ( ( A e. CC /\ B e. CC ) /\ C e. CC ) /\ ( ( ( -. A = B /\ -. B = C ) /\ -. A = C ) /\ -. ( ( C - A ) / ( B - A ) ) e. RR ) ) /\ ( abs ` ( A - B ) ) = ( abs ` ( A - C ) ) ) -> ( ( ( ( -. A = B /\ -. B = C ) /\ -. A = C ) /\ -. ( ( C - A ) / ( B - A ) ) e. RR ) /\ ( ( ( abs ` ( A - B ) ) = ( abs ` ( A - C ) ) \/ ( abs ` ( B - A ) ) = ( abs ` ( B - C ) ) ) \/ ( abs ` ( C - A ) ) = ( abs ` ( C - B ) ) ) ) ) $=
    ( cc wcel wa wceq wn cmin co cdiv cr cabs cfv wo simpl simpr syl orc jca wb biid a1i mpbird ) ADEZBDEZFZCDEZFZABGZHZBCGZHZFZACGZHZFZCAIJZBAIJZKJZLEZHZFZFZABIJZMNZACIJZMNZGZFZVCVIUSMNZBCIJZMNZGZOZURMNZCBIJZMNZGZOZFZWAVJVCVTVJVDVCVDVIPUIVCQRVJVOVTVJVIVOVDVIQVIVNSRVOVSSRTWAWAUAVJWAUBUCUD $.
$}
