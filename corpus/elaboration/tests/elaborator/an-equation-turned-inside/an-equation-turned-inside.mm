$( tests/elaborator/an-equation-turned-inside/an-equation-turned-inside, elaborated from tests/elaborator/an-equation-turned-inside.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.elaborator.an-equation-turned-inside.an-equation-turned-inside $p |- ( ( ( ( A e. RR /\ B e. RR ) /\ ( A = 1 <-> ( B + 0 ) = 2 ) ) /\ -. 2 = B ) -> -. A = 1 ) $=
    ( cr wcel wa c1 wceq cc0 caddc co c2 wb wn wne simpr neqcomd cc simpl syl recn addrid eqcomd eqeq1d notbid mpbid df-ne a1i bicomd mtbird ) ACDZBCDZEZAFGZBHIJZKGZLZEZKBGZMZEZUMUOUTUNKNZUOMZUTVBVAUTBKGZMVBUTKBUQUSOPUTVCUOUTBUNKUTUNBUTBQDZUNBGUTUKVDUTUQUKUQUSRZUQULUKULUPRUJUKOSSBTSBUASUBUCUDUEUTVAVBVAVBLZUTUNKUFZUGZUHUEVHUEUTUQUPVEULUPOSUI $.
$}
