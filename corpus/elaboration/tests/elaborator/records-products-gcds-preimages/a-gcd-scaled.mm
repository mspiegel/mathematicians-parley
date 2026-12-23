$( tests/elaborator/records-products-gcds-preimages/a-gcd-scaled, elaborated from tests/elaborator/records-products-gcds-preimages.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.elaborator.records-products-gcds-preimages.a-gcd-scaled $p |- ( ( A e. ZZ /\ B e. ZZ ) -> ( ( 3 x. A ) gcd ( 3 x. B ) ) = ( 3 x. ( A gcd B ) ) ) $=
    ( cz wcel wa c3 cn0 w3a cmul co cgcd wceq 3nn0 a1i simpl id syl simpr 3jca mulgcd ) ACDZBCDZEZFGDZUAUBHFAIJFBIJKJFABKJIJLUCUDUAUBUDUCMNUCUAUAUAUBOUAPQUAUBRSFABTQ $.
$}
