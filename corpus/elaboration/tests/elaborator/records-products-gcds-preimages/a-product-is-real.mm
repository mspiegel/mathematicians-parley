$( tests/elaborator/records-products-gcds-preimages/a-product-is-real, elaborated from tests/elaborator/records-products-gcds-preimages.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  $d A k $.
  $d B k $.
  tests.elaborator.records-products-gcds-preimages.a-product-is-real $p |- ( ( A e. NN /\ B : ( 1 ... A ) --> RR ) -> prod_ k e. ( 1 ... A ) ( B ` k ) e. RR ) $=
    ( cn wcel c1 cfz co cr wf wa cv cfv cfn fzfi a1i simpr ffvelcdmda fprodrecl ) ADEZFAGHZIBJZKZUACLZBMCUANEUCFAOPUCUAIUDBTUBQRS $.
$}
