$( tests/elaborator/a-point-said-back-over-the-plane/a-point-said-back-over-the-plane, elaborated from tests/elaborator/a-point-said-back-over-the-plane.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  $d A m $.
  $d B m $.
  tests.elaborator.a-point-said-back-over-the-plane.a-point-said-back-over-the-plane $p |- ( ( ( A e. CC /\ B e. CC ) /\ ( abs ` ( A - B ) ) = 1 ) -> E. m e. CC ( abs ` ( m - B ) ) = 1 ) $=
    ( cc wcel wa cmin co cabs cfv c1 wceq cv wrex simpl id syl simpr jca oveq1d fveq2d eqeq1d rspcev ) ADEZBDEZFZABGHZIJZKLZFZUDUIFCMZBGHZIJZKLZCDNUJUDUIUJUFUDUFUIOUFUDUDUDUEOUDPQQUFUIRSUNUICADUKALZUMUHKUOULUGIUOUKABGUOPTUAUBUCQ $.
$}
