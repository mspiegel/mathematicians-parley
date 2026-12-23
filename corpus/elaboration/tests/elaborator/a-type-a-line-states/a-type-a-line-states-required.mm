$( tests/elaborator/a-type-a-line-states/a-type-a-line-states-required, elaborated from tests/elaborator/a-type-a-line-states.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.elaborator.a-type-a-line-states.a-type-a-line-states-required $p |- ( ( ( ( ( A e. _V /\ B e. _V ) /\ C Fn A ) /\ C : A --> B ) /\ D e. A ) -> ( C ` D ) e. B ) $=
    ( cvv wcel wa wfn wf cfv simpl simpr syl jca ffvelcdm ) AEFZBEFZGZCAHZGZABCIZGZDAFZGZUAUCGDCJBFUDUAUCUDUBUAUBUCKTUALMUBUCLNABDCOM $.
$}
