$( tests/notations/matrices/a-column-replaced, elaborated from tests/notations/matrices.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/definitions.mm $]

${
  $d A m $.
  $d B m $.
  $d C m $.
  $d D m $.
  tests.notations.matrices.a-column-replaced $p |- ( ( ( ( ( A e. NN /\ B e. ( RR ^m ( ( 1 ... A ) X. ( 1 ... A ) ) ) ) /\ C e. ( RR ^m ( 1 ... A ) ) ) /\ D e. ( 1 ... A ) ) /\ ( ( ( 1 ... A ) maDet CCfld ) ` ( ( ( 1r ` ( ( 1 ... A ) Mat RRfld ) ) ( ( 1 ... A ) matRepV CCfld ) C ) ` D ) ) = ( ( ( 1 ... A ) maDet CCfld ) ` B ) ) -> ( ( ( 1 ... A ) maDet CCfld ) ` B ) = ( ( ( 1 ... A ) maDet CCfld ) ` ( ( ( 1r ` ( ( 1 ... A ) Mat RRfld ) ) ( ( 1 ... A ) matRepV CCfld ) C ) ` D ) ) ) $=
    ( cn wcel cr c1 cfz co cxp cmap wa crefld cmat cur cfv ccnfld cmatrepV cmdat wceq vm cv wex cvv fvex a1i elisset syl simpl simpr oveq1d fveq1d fveq2d eqeq1d bicomd mpbid wb eqcom eqeq2d ex exlimdv mpd ) AEFZBGHAIJZVEKZLJZFZMZCGVELJZFZMZDVEFZMZDVENOJZPQZCVERSJZJZQZVERTJZQZBVTQZUAZMZUBUCZVPUAZUBUDZWBWAUAZWDVPUEFZWGWIWDVOPUFUGUBVPUEUHUIWDWFWHUBWDWFWHWDWFMZWBDWECVQJZQZVTQZUAZWHWJWMWBUAZWNWJWCWOWJWDWCWDWFUJVNWCUKUIWJWOWCWJWMWAWBWJWLVSVTWJDWKVRWJWEVPCVQWDWFUKZULZUMZUNZUOUPUQWOWNURWJWMWBUSUGUQWJWMWAWBWSUTUQVAVBVC $.
$}
