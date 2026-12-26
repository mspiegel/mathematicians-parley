$( tests/elaborator/listed-sets-in-any-order/a-pair-inside-a-subset, elaborated from tests/elaborator/listed-sets-in-any-order.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.elaborator.listed-sets-in-any-order.a-pair-inside-a-subset $p |- ( ( ( A e. _V /\ B e. A ) /\ C e. A ) -> { C , B } C_ A ) $=
    ( cvv wcel wa cpr wss simpl simpr syl jca prssi wceq prcom a1i eqcomd sseq1d mpbid ) ADEZBAEZFZCAEZFZBCGZAHZCBGZAHUDUAUCFUFUDUAUCUDUBUAUBUCITUAJKUBUCJLBCAMKUDUEUGAUDUGUEUGUENUDCBOPQRS $.
$}
