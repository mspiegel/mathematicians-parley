$( tests/notations/powers/a-complex-power, elaborated from tests/notations/powers.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.notations.powers.a-complex-power $p |- ( ( A e. CC /\ B e. CC ) -> ( A ^c B ) e. CC ) $=
    ( cc wcel wa ccxp co simpl id syl simpr jca cxpcl ) ACDZBCDZEZPABFGCDPNOPNNNOHNIJNOKLABMJ $.
$}
