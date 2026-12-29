$( tests/elaborator/a-permutation-put-and-applied/two-permutations, elaborated from tests/elaborator/a-permutation-put-and-applied.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.elaborator.a-permutation-put-and-applied.two-permutations $p |- ( ( ( ( ( A e. _V /\ B e. ( Base ` ( SymGrp ` A ) ) ) /\ C e. ( Base ` ( SymGrp ` A ) ) ) /\ B = C ) /\ D e. A ) -> ( B ` D ) = ( C ` D ) ) $=
    ( cvv wcel csymg cfv cbs wa wceq simpl simpr syl fveq1d ) AEFZBAGHZIHZFZJZCRFZJZBCKZJZDAFZJZDBCUFUDUCUDUELUBUCMNO $.
$}
