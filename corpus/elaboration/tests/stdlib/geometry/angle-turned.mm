$( tests/stdlib/geometry/angle-turned, elaborated from tests/stdlib/geometry.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/proved.mm $]

${
  tests.stdlib.geometry.angle-turned $p |- ( ( ( ( ( ( A e. CC /\ B e. CC ) /\ C e. CC ) /\ -. A = B ) /\ -. C = B ) /\ -. A = C ) -> ( abs ` ( ( A - B ) ang ( C - B ) ) ) = ( abs ` ( ( C - B ) ang ( A - B ) ) ) ) $=
    ( cc wcel wa wceq wn cmin co cang cabs cfv wne simpl simpr syl wb df-ne a1i bicomd mpbid jca w3a wi id 3jca gangsym3 mpd ) ADEZBDEZFZCDEZFZABGZHZFZCBGZHZFZACGZHZFZUPUSFZABIJZCBIJZKJZLMZVFVEKJZLMZGZVCUPUSVCABNZUPVCUPVLVCUTUPUTVBOZUTUQUPUQUSOZUNUPPQQVCVLUPVLUPRZVCABSZTZUAUBVQUBVCCBNZUSVCUSVRVCUTUSVMUQUSPQVCVRUSVRUSRZVCCBSZTZUAUBWAUBUCVCUJUKUMUDVDVKUEVCUJUKUMVCUTUJVMUTUQUJVNUQUNUJUNUPOZUNULUJULUMOZULUJUJUJUKOUJUFQQQQQVCUTUKVMUTUQUKVNUQUNUKWBUNULUKWCUJUKPQQQQVCUTUMVMUTUQUMVNUQUNUMWBULUMPQQQUGABCUHQUI $.
$}
