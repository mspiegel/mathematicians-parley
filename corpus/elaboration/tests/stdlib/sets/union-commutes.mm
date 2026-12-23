$( tests/stdlib/sets/union-commutes, elaborated from tests/stdlib/sets.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.stdlib.sets.union-commutes $p |- ( ( A e. _V /\ B e. _V ) -> ( A u. B ) = ( B u. A ) ) $=
    ( cun wceq cvv wcel wa uncom a1i ) ABCBACDAEFBEFGABHI $.
$}
