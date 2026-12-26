$( tests/elaborator/identity-left-out/two-witnesses-without-a-zero, elaborated from tests/elaborator/identity-left-out.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  $d p q $.
  $d A p q $.
  $d B p q $.
  $d C p q $.
  $d D p q $.
  tests.elaborator.identity-left-out.two-witnesses-without-a-zero $p |- ( ( ( ( ( A e. ZZ /\ B e. ZZ ) /\ C e. ZZ ) /\ D e. ZZ ) /\ ( C x. B ) = ( A + D ) ) -> E. p e. ZZ E. q e. ZZ ( ( p x. B ) + 0 ) = ( A + q ) ) $=
    ( cz wcel wa cmul co caddc wceq cc0 cv wrex simpl simpr syl cc zcn mulcld addrid eqcomd eqeq1d mpbid jca id oveq2d eqeq2d rspcev oveq1d rexbidva ) AGHZBGHZIZCGHZIZDGHZIZCBJKZADLKZMZIZUQVANLKZAEOZLKZMZEGPZIFOZBJKZNLKZVGMZEGPZFGPVDUQVIVDUTUQUTVCQZUTURUQURUSQZUPUQRZSZSZVDUSVEVBMZIVIVDUSVTVDUTUSVOURUSRSVDVCVTUTVCRVDVAVEVBVDVEVAVDVATHVEVAMVDCBVDUQCTHVSCUASVDUOBTHVDUTUOVOUTURUOVPURUPUOUPUQQUNUORSSSBUASUBVAUCSUDUEUFUGVHVTEDGVFDMZVGVBVEWAVFDALWAUHUIUJUKSUGVNVIFCGVJCMZVMVHEGWBVFGHZIZVLVEVGWDVKVANLWDVJCBJWDWBWBWBWCQWBUHSULULUEUMUKS $.
$}
