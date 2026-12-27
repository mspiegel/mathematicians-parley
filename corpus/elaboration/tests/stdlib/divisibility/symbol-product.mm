$( tests/stdlib/divisibility/symbol-product, elaborated from tests/stdlib/divisibility.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.stdlib.divisibility.symbol-product $p |- ( ( ( A e. ZZ /\ B e. ZZ ) /\ C e. NN ) -> ( ( A x. B ) /L C ) = ( ( A /L C ) x. ( B /L C ) ) ) $=
    ( cz wcel wa cn cn0 w3a cmul co clgs wceq simpl id syl simpr nnnn0 3jca lgsdirnn0 ) ADEZBDEZFZCGEZFZUAUBCHEZIABJKCLKACLKBCLKJKMUEUAUBUFUEUCUAUCUDNZUCUAUAUAUBNUAOPPUEUCUBUGUAUBQPUEUDUFUCUDQCRPSABCTP $.
$}
