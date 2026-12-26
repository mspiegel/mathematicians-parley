$( tests/stdlib/numbers/power-of-product, elaborated from tests/stdlib/numbers.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.stdlib.numbers.power-of-product $p |- ( ( ( A e. CC /\ B e. CC ) /\ C e. NN0 ) -> ( ( A x. B ) ^ C ) = ( ( A ^ C ) x. ( B ^ C ) ) ) $=
    ( cc wcel wa cn0 w3a cmul co cexp wceq simpl id syl simpr 3jca mulexp ) ADEZBDEZFZCGEZFZSTUBHABIJCKJACKJBCKJIJLUCSTUBUCUASUAUBMZUASSSTMSNOOUCUATUDSTPOUAUBPQABCRO $.
$}
