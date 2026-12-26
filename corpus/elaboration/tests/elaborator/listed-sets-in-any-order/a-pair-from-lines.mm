$( tests/elaborator/listed-sets-in-any-order/a-pair-from-lines, elaborated from tests/elaborator/listed-sets-in-any-order.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/sets/subset-antisymmetric.mm $]

${
  tests.elaborator.listed-sets-in-any-order.a-pair-from-lines $p |- ( ( ( ( ( A e. _V /\ B e. _V ) /\ C e. _V ) /\ { B , C } C_ A ) /\ A C_ { B , C } ) -> A = { C , B } ) $=
    ( cvv wcel wa cpr wss wceq simpl id syl prex a1i jca simpr stdlib.sets.subset-antisymmetric prcom eqcomd eqeq2d mpbid ) ADEZBDEZFZCDEZFZBCGZAHZFZAUGHZFZAUGIZACBGZIUKUBUGDEZFZUJFZUHFULUKUPUHUKUOUJUKUBUNUKUIUBUIUJJZUIUFUBUFUHJUFUDUBUDUEJUDUBUBUBUCJUBKLLLLUNUKBCMNOUIUJPOUKUIUHUQUFUHPLOAUGQLUKUGUMAUKUMUGUMUGIUKCBRNSTUA $.
$}
