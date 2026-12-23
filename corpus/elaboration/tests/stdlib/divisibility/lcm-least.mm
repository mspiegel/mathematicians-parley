$( tests/stdlib/divisibility/lcm-least, elaborated from tests/stdlib/divisibility.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  $d A k $.
  $d B k $.
  tests.stdlib.divisibility.lcm-least $p |- ( ( A e. ZZ /\ B e. ZZ ) -> A. k e. ZZ ( ( A || k /\ B || k ) -> ( A lcm B ) || k ) ) $=
    ( cz wcel wa cv cdvds wbr clcm co wi w3a simpr simpl id syl 3jca lcmdvds ralrimiva ) ADEZBDEZFZACGZHIZBUDHIZFZABJKZUDHIZLZCDUCUDDEZFZUKUAUBMUJULUKUAUBUCUKNULUCUAUCUKOZUCUAUAUAUBOUAPQQULUCUBUMUAUBNQRUDABSQT $.
$}
