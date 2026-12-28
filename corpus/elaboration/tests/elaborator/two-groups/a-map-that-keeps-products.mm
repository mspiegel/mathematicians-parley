$( tests/elaborator/two-groups/a-map-that-keeps-products, elaborated from tests/elaborator/two-groups.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  $d g h $.
  $d A g h $.
  $d B g h $.
  $d C g h $.
  $d D g h $.
  tests.elaborator.two-groups.a-map-that-keeps-products $p |- ( ( ( ( ( A e. Grp /\ B e. Grp ) /\ C : ( Base ` A ) --> ( Base ` B ) ) /\ A. g e. ( Base ` A ) A. h e. ( Base ` A ) ( C ` ( g ( +g ` A ) h ) ) = ( ( C ` g ) ( +g ` B ) ( C ` h ) ) ) /\ D e. ( Base ` A ) ) -> ( C ` ( D ( +g ` A ) D ) ) = ( ( C ` D ) ( +g ` B ) ( C ` D ) ) ) $=
    ( cgrp wcel wa cbs cfv wf cv cplusg co wceq wral simpl simpr syl wi id oveq1d fveq2d eqeq12d ralbidva rspcv mpd oveq2d ) AGHZBGHZIZAJKZBJKZCLZIZEMZFMZANKZOZCKZUQCKZURCKZBNKZOZPZFUMQZEUMQZIZDUMHZIZDURUSOZCKZDCKZVCVDOZPZFUMQZDDUSOZCKZVNVNVDOZPZVKVHVQVKVIVHVIVJRUPVHSTVKVJVHVQUAVIVJSZVGVQEDUMUQDPZVFVPFUMWCURUMHZIZVAVMVEVOWEUTVLCWEUQDURUSWEWCWCWCWDRZWCUBZTZUCUDWEVBVNVCVDWEUQDCWHUDUCUEUFUGTUHVKVJVQWAUAWBVPWAFDUMURDPZVMVSVOVTWIVLVRCWIURDDUSWIUBZUIUDWIVCVNVNVDWIURDCWJUDUIUEUGTUH $.
$}
