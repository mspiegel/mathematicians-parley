$( tests/elaborator/a-cancelled-factor-against-a-dropped-one/the-one-dropped-on-the-right, elaborated from tests/elaborator/a-cancelled-factor-against-a-dropped-one.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.elaborator.a-cancelled-factor-against-a-dropped-one.the-one-dropped-on-the-right $p |- ( ( ( ( A e. RR /\ B e. RR ) /\ -. A = 0 ) /\ ( ( 2 x. B ) x. A ) = A ) -> ( 2 x. B ) = 1 ) $=
    ( cr wcel wa cc0 wceq wn c2 cmul co c1 cc 2re a1i simpl simpr syl remulcld recn 1re id wne wb df-ne mpbird mullid eqcomd eqeq2d mpbid mulcan2ad ) ACDZBCDZEZAFGZHZEZIBJKZAJKZAGZEZURLAVAURCDURMDVAIBICDVANOVAUQUMUQUTPZUQUNUMUNUPPZULUMQRRSURTRVALCDZLMDVDVAUAOLTRVAULAMDZVAUQULVBUQUNULVCUNULULULUMPZULUBZRZRZRZATZRZVAAFUCZUPVAUQUPVBUNUPQRVMUPUDVAAFUEOUFVAUTUSLAJKZGUQUTQVAAVNUSVAVNAVAVEVNAGVLAUGRUHUIUJUK $.
$}
