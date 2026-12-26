$( tests/elaborator/identity-elements/arithmetic-link/dropped, elaborated from tests/elaborator/identity-elements/arithmetic-link.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.elaborator.identity-elements.arithmetic-link.dropped $p |- ( ( ( A e. ZZ /\ B e. ZZ ) /\ B = ( ( A + 0 ) + ( 1 + 1 ) ) ) -> B = ( A + 2 ) ) $=
    ( cz wcel wa cc0 caddc co c1 wceq c2 simpr cc simpl id syl zcn addrid oveq1d eqid oveq12i 1p1e2 eqtri eqtr4i a1i oveq2d eqtrd ) ACDZBCDZEZBAFGHZIIGHZGHZJZEZBUMAKGHZUJUNLUOUMAULGHUPUOUKAULGUOAMDZUKAJUOUHUQUOUJUHUJUNNUJUHUHUHUINUHOPPAQPARPSUOULKAGULKJUOULKKULULKIIIIGITZURUAUBUCKTUDUEUFUGUG $.
$}
