$( tests/elaborator/records-products-gcds-preimages/a-gcd-scaled-by-an-integer, elaborated from tests/elaborator/records-products-gcds-preimages.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.elaborator.records-products-gcds-preimages.a-gcd-scaled-by-an-integer $p |- ( ( ( A e. ZZ /\ B e. ZZ ) /\ C e. ZZ ) -> ( ( C x. A ) gcd ( C x. B ) ) = ( abs ` ( C x. ( A gcd B ) ) ) ) $=
    ( cz wcel wa w3a cmul co cgcd cabs cfv wceq simpr simpl id syl 3jca absmulgcd ) ADEZBDEZFZCDEZFZUCTUAGCAHICBHIJICABJIHIKLMUDUCTUAUBUCNUDUBTUBUCOZUBTTTUAOTPQQUDUBUAUETUANQRCABSQ $.
$}
