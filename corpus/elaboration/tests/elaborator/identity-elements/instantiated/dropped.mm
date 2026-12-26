$( tests/elaborator/identity-elements/instantiated/dropped, elaborated from tests/elaborator/identity-elements/instantiated.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  $d A k $.
  $d B k $.
  $d C k $.
  $d D k $.
  tests.elaborator.identity-elements.instantiated.dropped $p |- ( ( ( ( ( ( A e. _V /\ B e. _V ) /\ C : ZZ --> B ) /\ A. k e. ZZ ( C ` k ) = ( ( C ` k ) x. 1 ) ) /\ D e. ZZ ) /\ ( C ` D ) e. RR ) -> ( C ` D ) = ( C ` D ) ) $=
    ( cvv wcel wa cz wf cv cfv c1 cmul co wceq wral cr simpl simpr syl wi id fveq2d oveq1d eqeq12d rspcv mpd cc recn mulrid eqeq2d mpbid ) AFGZBFGZHZIBCJZHZEKZCLZUTMNOZPZEIQZHZDIGZHZDCLZRGZHZVGVGMNOZPZVGVGPVIVCVKVIVFVCVFVHSZVFVDVCVDVESURVCTUAUAVIVEVCVKUBVIVFVEVLVDVETUAVBVKEDIUSDPZUTVGVAVJVMUSDCVMUCZUDZVMUTVGMNVOUEUFUGUAUHVIVJVGVGVIVGUIGZVJVGPVIVHVPVFVHTVGUJUAVGUKUAULUM $.
$}
