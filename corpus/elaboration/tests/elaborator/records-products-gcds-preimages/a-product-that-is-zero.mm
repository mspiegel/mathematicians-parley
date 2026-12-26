$( tests/elaborator/records-products-gcds-preimages/a-product-that-is-zero, elaborated from tests/elaborator/records-products-gcds-preimages.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.elaborator.records-products-gcds-preimages.a-product-that-is-zero $p |- ( ( ( A e. RR /\ B e. RR ) /\ ( A x. B ) = 0 ) -> ( A = 0 \/ B = 0 ) ) $=
    ( cr wcel wa cmul co cc0 wceq wo simpr cc wb simpl id syl recn jca mul0or mpbid ) ACDZBCDZEZABFGZHIZEZUEAHIZBHIZJZUCUEKUFALDZBLDZEUEUIMUFUJUKUFUAUJUFUCUAUCUENZUCUAUAUAUBNUAOPPAQPUFUBUKUFUCUBULUAUBKPBQPRABSPT $.
$}
