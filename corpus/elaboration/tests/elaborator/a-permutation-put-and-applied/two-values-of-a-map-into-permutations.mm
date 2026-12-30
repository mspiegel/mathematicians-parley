$( tests/elaborator/a-permutation-put-and-applied/two-values-of-a-map-into-permutations, elaborated from tests/elaborator/a-permutation-put-and-applied.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.elaborator.a-permutation-put-and-applied.two-values-of-a-map-into-permutations $p |- ( ( ( ( ( ( ( A e. _V /\ B e. _V ) /\ C : A --> ( Base ` ( SymGrp ` B ) ) ) /\ D e. A ) /\ E e. ( Base ` ( SymGrp ` B ) ) ) /\ ( C ` D ) = E ) /\ F e. B ) -> ( ( C ` D ) ` F ) = ( E ` F ) ) $=
    ( cvv wcel wa csymg cfv cbs wf wceq simpl simpr syl fveq1d ) AGHZBGHZIZABJKZLKZCMZIZDAHZIZEUCHZIZDCKZENZIZFBHZIZFUJEUNULUKULUMOUIUKPQR $.
$}
