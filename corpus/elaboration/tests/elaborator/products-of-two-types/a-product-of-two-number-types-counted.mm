$( tests/elaborator/products-of-two-types/a-product-of-two-number-types-counted, elaborated from tests/elaborator/products-of-two-types.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.elaborator.products-of-two-types.a-product-of-two-number-types-counted $p |- ( ( ( ( A e. ~P ZZ /\ B e. ~P QQ ) /\ A e. Fin ) /\ B e. Fin ) -> ( # ` ( A X. B ) ) = ( ( # ` A ) x. ( # ` B ) ) ) $=
    ( cz cpw wcel cq wa cfn cxp chash cfv cmul co wceq simpl simpr syl jca hashxp ) ACDZEZBFDZEZGZAHEZGZBHEZGZUEUGGABIJKAJKBJKLMNUHUEUGUHUFUEUFUGOUDUEPQUFUGPRABSQ $.
$}
