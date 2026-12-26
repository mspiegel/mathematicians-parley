$( tests/elaborator/identity-elements/arithmetic-link/control, elaborated from tests/elaborator/identity-elements/arithmetic-link.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.elaborator.identity-elements.arithmetic-link.control $p |- ( ( ( A e. ZZ /\ B e. ZZ ) /\ B = ( A + ( 1 + 1 ) ) ) -> B = ( A + 2 ) ) $=
    ( cz wcel wa c1 caddc co wceq c2 simpr eqid oveq12i 1p1e2 eqtri eqtr4i a1i oveq2d eqtrd ) ACDZBCDZEZBAFFGHZGHZIZEZBUDAJGHUBUEKUFUCJAGUCJIUFUCJJUCUCJFFFFGFLZUGMNOJLPQRS $.
$}
