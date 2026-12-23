$( tests/stdlib/numbers/abs-product, elaborated from tests/stdlib/numbers.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.stdlib.numbers.abs-product $p |- ( ( A e. RR /\ B e. RR ) -> ( abs ` ( A x. B ) ) = ( ( abs ` A ) x. ( abs ` B ) ) ) $=
    ( cr wcel wa cc cmul co cabs cfv wceq simpl id syl recn simpr jca absmul ) ACDZBCDZEZAFDZBFDZEABGHIJAIJBIJGHKUAUBUCUASUBUASSSTLSMNAONUATUCSTPBONQABRN $.
$}
