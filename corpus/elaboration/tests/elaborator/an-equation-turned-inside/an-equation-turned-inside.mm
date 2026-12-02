$( tests/elaborator/an-equation-turned-inside/an-equation-turned-inside, elaborated from tests/elaborator/an-equation-turned-inside.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/definitions.mm $]

${
  tests.elaborator.an-equation-turned-inside.an-equation-turned-inside $p |- ( ( ( ( A e. RR /\ B e. RR ) /\ ( A = 1 <-> ( B + 0 ) = 2 ) ) /\ -. 2 = B ) -> -. A = 1 ) $=
    ( cr wcel wa c1 wceq cc0 caddc co c2 wb wn wne simpr neqcomd cc simpl syl recn addrid eqcomd eqeq1d notbid mpbid df-ne a1i bicomd mtbird ) ACDZBCDZEZAFGZBHIJZKGZLZEZKBGZMZEZUMUOUTUNKNZUOMZUTVBVAUTBKGZMVBUTKBUQUSOPUTVCUOUTBUNKUTUNBUTBQDZUNBGUTUKVDUTUQUKUQUSRZUQULUKULUPRUJUKOSSBTSBUASUBUCUDUEUTVAVBVAVBLZUTUNKUFZUGZUHUEVHUEUTUQUPVEULUPOSUI $.
$}
