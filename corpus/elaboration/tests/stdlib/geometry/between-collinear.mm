$( tests/stdlib/geometry/between-collinear, elaborated from tests/stdlib/geometry.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/proved.mm $]

${
  tests.stdlib.geometry.between-collinear $p |- ( ( ( ( A e. CC /\ B e. CC ) /\ C e. CC ) /\ ( B =/= A /\ ( ( C - A ) / ( B - A ) ) e. RR /\ ( ( C - A ) / ( B - A ) ) < 0 ) ) -> ( C = A \/ ( ( B - C ) / ( A - C ) ) e. RR ) ) $=
    ( cc wcel wa wne cmin co cdiv cr cc0 clt wbr w3a wceq wo wn simpr simp1d wb df-ne a1i mpbid mpbird simp2d simp3d 3jca wi simpl id syl gbetcol mpd ) ADEZBDEZFZCDEZFZBAGZCAHIZBAHIZJIZKEZVCLMNZOZFZVFCAPZBCHIZACHIZJIZKEZQZVGUTVDVEVGUTBAPZRZVGUTVOVGUTVDVEUSVFSZTUTVOUAZVGBAUBZUCZUDVSUEVGUTVDVEVPUFVGUTVDVEVPUGUHVGUOUPUROVFVMUIVGUOUPURVGUSUOUSVFUJZUSUQUOUQURUJZUQUOUOUOUPUJUOUKULULULVGUSUPVTUSUQUPWAUOUPSULULVGUSURVTUQURSULUHABCUMULUN $.
$}
