$( tests/elaborator/reading-equations/an-equation-turned-in-a-transitivity, elaborated from tests/elaborator/reading-equations.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.elaborator.reading-equations.an-equation-turned-in-a-transitivity $p |- ( ( ( ( ( A e. RR /\ B e. RR ) /\ C e. RR ) /\ B = A ) /\ B < C ) -> A < C ) $=
    ( cr wcel wa wceq clt wbr simpl simpr syl eqcomd eqbrtrd ) ADEZBDEZFZCDEZFZBAGZFZBCHIZFZABCHUCBAUCUATUAUBJSTKLMUAUBKN $.
$}
