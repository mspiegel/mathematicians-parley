$( tests/stdlib/sets/intersection-distributes, elaborated from tests/stdlib/sets.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.stdlib.sets.intersection-distributes $p |- ( ( ( A e. _V /\ B e. _V ) /\ C e. _V ) -> ( A i^i ( B u. C ) ) = ( ( A i^i B ) u. ( A i^i C ) ) ) $=
    ( cun cin wceq cvv wcel wa indi a1i ) ABCDEABEACEDFAGHBGHICGHIABCJK $.
$}
