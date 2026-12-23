$( tests/stdlib/numbers/power-of-power, elaborated from tests/stdlib/numbers.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.stdlib.numbers.power-of-power $p |- ( ( ( A e. CC /\ B e. NN0 ) /\ C e. NN0 ) -> ( A ^ ( B x. C ) ) = ( ( A ^ B ) ^ C ) ) $=
    ( cc wcel cn0 wa w3a cmul co cexp wceq simpl id syl simpr 3jca expmul ) ADEZBFEZGZCFEZGZSTUBHABCIJKJABKJCKJLUCSTUBUCUASUAUBMZUASSSTMSNOOUCUATUDSTPOUAUBPQABCRO $.
$}
