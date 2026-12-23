$( tests/elaborator/textbook-exercise-shapes/a-substitution-back-through-a-name, elaborated from tests/elaborator/textbook-exercise-shapes.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  $d A m $.
  $d B m $.
  $d C m $.
  tests.elaborator.textbook-exercise-shapes.a-substitution-back-through-a-name $p |- ( ( ( ( A e. RR /\ B e. RR ) /\ C e. RR ) /\ ( abs ` ( B - ( A / 2 ) ) ) < C ) -> ( abs ` ( B - ( A / 2 ) ) ) < C ) $=
    ( cr wcel wa c2 cdiv co cmin cabs cfv clt wbr vm cv wceq wex cvv ovex a1i elisset syl simpl simpr eqcomd oveq2d fveq2d breq1d mpbid ex exlimdv mpd ) ADEZBDEZFZCDEZFZBAGHIZJIZKLZCMNZFZOPZUSQZORZVBVCUSSEZVFVGVCAGHTUAOUSSUBUCVCVEVBOVCVEVBVCVEFZBVDJIZKLZCMNZVBVHVBVKVHVCVBVCVEUDURVBUEUCVHVAVJCMVHUTVIKVHUSVDBJVHVDUSVCVEUEZUFUGUHUIUJVHVJVACMVHVIUTKVHVDUSBJVLUGUHUIUJUKULUM $.
$}
