$( tests/elaborator/reading-equations/a-chain-pair-in-a-transitivity, elaborated from tests/elaborator/reading-equations.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.elaborator.reading-equations.a-chain-pair-in-a-transitivity $p |- ( ( ( ( ( ( A e. RR /\ B e. RR ) /\ C e. RR ) /\ D e. RR ) /\ ( A = B /\ B = C ) ) /\ C < D ) -> A < D ) $=
    ( cr wcel wa wceq clt wbr simpl simpr syl simpld simprd eqtrd eqbrtrd ) AEFZBEFZGZCEFZGZDEFZGZABHZBCHZGZGZCDIJZGZACDIUJABCUJUEUFUJUHUGUHUIKZUDUGLZMZNUJUEUFUMOPUHUILQ $.
$}
