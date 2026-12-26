$( tests/stdlib/counting/union-finite, elaborated from tests/stdlib/counting.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.stdlib.counting.union-finite $p |- ( ( ( ( A e. _V /\ B e. _V ) /\ A e. Fin ) /\ B e. Fin ) -> ( A u. B ) e. Fin ) $=
    ( cvv wcel wa cfn cun simpl simpr syl jca unfi ) ACDZBCDZEZAFDZEZBFDZEZPREABGFDSPRSQPQRHOPIJQRIKABLJ $.
$}
