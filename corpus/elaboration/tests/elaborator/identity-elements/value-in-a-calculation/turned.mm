$( tests/elaborator/identity-elements/value-in-a-calculation/turned, elaborated from tests/elaborator/identity-elements/value-in-a-calculation.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  $d k m y $.
  $d A k m y $.
  $d B k m y $.
  $d C k m y $.
  tests.elaborator.identity-elements.value-in-a-calculation.turned $p |- ( ( ( A e. RR /\ B e. RR ) /\ C e. ( A [,] B ) ) -> ( 1 + ( ( y e. ( A [,] B ) |-> ( 2 x. y ) ) ` C ) ) = ( 1 + ( 2 x. C ) ) ) $=
    ( cr wcel wa cicc co vk cv vm c2 cmul cmpt wceq wex c1 cfv caddc cvv ovex a1i mptexg syl elisset simpr fveq1d oveq2d eqid id simpl fvmptd3 eqtrd eqcomd eqeq2d eqeq12d bitrd mpbid ex exlimdv mpd ) BEFZCEFZGZDBCHIZFZGZJKZLVFMLKZNIZOZPZJQZRDAVFMAKZNIZOZSZTIZRMDNIZTIZPZVHVLUAFZVNVHVFUAFZWCWDVHBCHUBUCLVFVKUAUDUEJVLUAUFUEVHVMWBJVHVMWBVHVMGZWARDVISZTIZPZWBWEWGWAWEWGRDVLSZTIZWAWEWFWIRTWEDVIVLVHVMUGZUHZUIZWEWIVTRTWELDVKVTVFVLUAVLUJZVJDPZVJDMNWOUKZUIZWEVHVGVHVMULZVEVGUGZUEZVTUAFZWEMDNUBZUCZUMZUIZUNUOWEWHWAWJPWBWEWGWJWAWMUPWEWAVSWJWAWEVTVRRTWEVRVTWEADVPVTVFVQUAVQUJVODPZVODMNXFUKUIWTXCUMUOUIXEUQURUSUTVAVB $.
$}
