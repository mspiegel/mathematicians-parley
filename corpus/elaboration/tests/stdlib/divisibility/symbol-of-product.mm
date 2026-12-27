$( tests/stdlib/divisibility/symbol-of-product, elaborated from tests/stdlib/divisibility.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/proved.mm $]

${
  tests.stdlib.divisibility.symbol-of-product $p |- ( ( ( A e. ZZ /\ B e. NN ) /\ C e. NN ) -> ( A /L ( B x. C ) ) = ( ( A /L B ) x. ( A /L C ) ) ) $=
    ( cz wcel cn wa w3a cmul co clgs wceq simpl id syl simpr 3jca glgsdi ) ADEZBFEZGZCFEZGZSTUBHABCIJKJABKJACKJIJLUCSTUBUCUASUAUBMZUASSSTMSNOOUCUATUDSTPOUAUBPQABCRO $.
$}
