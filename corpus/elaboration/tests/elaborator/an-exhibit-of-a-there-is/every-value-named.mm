$( tests/elaborator/an-exhibit-of-a-there-is/every-value-named, elaborated from tests/elaborator/an-exhibit-of-a-there-is.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  $d k y $.
  $d A k y $.
  $d B k y $.
  $d C k y $.
  tests.elaborator.an-exhibit-of-a-there-is.every-value-named $p |- ( ( ( ( A e. ZZ /\ B e. ZZ ) /\ C e. ZZ ) /\ ( A x. B ) = C ) -> E. y e. ZZ E. k e. ZZ ( A x. k ) = y ) $=
    ( cz wcel wa cmul co wceq cv wrex simpl simpr syl jca id oveq2d eqeq1d rspcev eqeq2d rexbidva ) BFGZCFGZHZDFGZHZBCIJZDKZHZUGBELZIJZDKZEFMZHUMALZKZEFMZAFMUKUGUOUKUHUGUHUJNZUFUGOPUKUEUJHUOUKUEUJUKUHUEUSUHUFUEUFUGNUDUEOPPUHUJOQUNUJECFULCKZUMUIDUTULCBIUTRSTUAPQURUOADFUPDKZUQUNEFVAULFGZHZUPDUMVCVAVAVAVBNVARPUBUCUAP $.
$}
