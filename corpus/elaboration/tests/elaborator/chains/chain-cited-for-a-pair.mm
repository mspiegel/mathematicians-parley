$( tests/elaborator/chains/chain-cited-for-a-pair, elaborated from tests/elaborator/chains.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.elaborator.chains.chain-cited-for-a-pair $p |- ( ( ( ( ( ( ( A e. RR /\ B e. RR ) /\ C e. RR ) /\ D e. RR ) /\ ( ( A = B /\ B = C ) /\ C = D ) ) /\ ( A + 1 ) = 5 ) /\ ( D x. 2 ) = 6 ) -> ( ( D + 1 ) = 5 /\ ( A x. 2 ) = 6 ) ) $=
    ( cr wcel wa wceq c1 caddc co c5 c2 cmul c6 simpl simpr syl simpld simprd eqtrd oveq1d eqeq1d mpbid eqcomd jca ) AEFZBEFZGZCEFZGZDEFZGZABHZBCHZGZCDHZGZGZAIJKZLHZGZDMNKZOHZGZDIJKZLHZAMNKZOHZVEVAVGVEVBVAVBVDPZUSVAQRVEUTVFLVEADIJVEACDVEABCVEUNUOVEUPUQVEVBURVJVBUSURUSVAPZUMURQZRZRZSZSZVEUNUOVOTZUAZVEUPUQVNTZUAZUBUCUDVEVDVIVBVDQVEVCVHOVEDAMNVEADVTUEUBUCUDUF $.
$}
