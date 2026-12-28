$( tests/elaborator/an-exhibit-of-a-there-is/two-values-and-a-there-is, elaborated from tests/elaborator/an-exhibit-of-a-there-is.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  $d k x y $.
  $d A k x y $.
  $d B k x y $.
  tests.elaborator.an-exhibit-of-a-there-is.two-values-and-a-there-is $p |- ( ( ( A e. ZZ /\ B e. ZZ ) /\ E. k e. ZZ ( A x. k ) = B ) -> E. x e. ZZ E. y e. ZZ E. k e. ZZ ( x x. k ) = y ) $=
    ( cz wcel wa cv cmul co wceq wrex simpl id syl simpr jca eqeq2d rexbidva rspcev oveq1d eqeq1d ) CFGZDFGZHZCEIZJKZDLZEFMZHZUDUHBIZLZEFMZBFMZHAIZUGJKZULLZEFMZBFMZAFMUKUDUOUKUFUDUFUJNZUFUDUDUDUENUDOPPUKUEUJHUOUKUEUJUKUFUEVAUDUEQPUFUJQRUNUJBDFULDLZUMUIEFVBUGFGZHZULDUHVDVBVBVBVCNVBOPSTUAPRUTUOACFUPCLZUSUNBFVEULFGZHZURUMEFVGVCHZUQUHULVHUPCUGJVHVGVEVGVCNVGVEVEVEVFNVEOPPUBUCTTUAP $.
$}
