$( tests/stdlib/numbers/power-of-product-integer, elaborated from tests/stdlib/numbers.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.stdlib.numbers.power-of-product-integer $p |- ( ( ( ( ( A e. CC /\ -. A = 0 ) /\ B e. CC ) /\ -. B = 0 ) /\ C e. ZZ ) -> ( ( A x. B ) ^ C ) = ( ( A ^ C ) x. ( B ^ C ) ) ) $=
    ( cc wcel cc0 wceq wn wa cz wne w3a cmul co cexp simpl id syl simpr wb df-ne a1i mpbird jca 3jca mulexpz ) ADEZAFGZHZIZBDEZIZBFGZHZIZCJEZIZUGAFKZIZUKBFKZIZUPLABMNCONACONBCONMNGUQUSVAUPUQUGURUQUOUGUOUPPZUOULUGULUNPZULUJUGUJUKPZUJUGUGUGUIPUGQRRRRUQURUIUQUOUIVBUOULUIVCULUJUIVDUGUISRRRURUITUQAFUAUBUCUDUQUKUTUQUOUKVBUOULUKVCUJUKSRRUQUTUNUQUOUNVBULUNSRUTUNTUQBFUAUBUCUDUOUPSUEABCUFR $.
$}
