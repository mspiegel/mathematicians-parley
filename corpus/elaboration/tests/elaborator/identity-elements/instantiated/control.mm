$( tests/elaborator/identity-elements/instantiated/control, elaborated from tests/elaborator/identity-elements/instantiated.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/definitions.mm $]

${
  $d A k $.
  $d B k $.
  $d C k $.
  $d D k $.
  tests.elaborator.identity-elements.instantiated.control $p |- ( ( ( ( ( A e. _V /\ B e. _V ) /\ C : ZZ --> B ) /\ A. k e. ZZ ( C ` k ) = ( C ` k ) ) /\ D e. ZZ ) -> ( C ` D ) = ( C ` D ) ) $=
    ( cvv wcel wa cz wf cv cfv wceq wral simpl simpr syl wi id fveq2d eqeq12d rspcv mpd ) AFGZBFGZHZIBCJZHZEKZCLZUJMZEINZHZDIGZHZULDCLZUPMZUOUMULUMUNOUHULPQUOUNULUQRUMUNPUKUQEDIUIDMZUJUPUJUPURUIDCURSZTZUTUAUBQUC $.
$}
