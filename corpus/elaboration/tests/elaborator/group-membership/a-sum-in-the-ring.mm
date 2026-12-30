$( tests/elaborator/group-membership/a-sum-in-the-ring, elaborated from tests/elaborator/group-membership.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/proved.mm $]

${
  tests.elaborator.group-membership.a-sum-in-the-ring $p |- ( ( ( ( A e. Grp /\ B e. ( Base ` A ) ) /\ C e. ( Base ` A ) ) /\ D e. ( Base ` ( ( Z/nZ ` 2 ) MndRing A ) ) ) -> ( ( ( ( 1r ` ( ( Z/nZ ` 2 ) MndRing A ) ) ( +g ` ( ( Z/nZ ` 2 ) MndRing A ) ) ( ( ( Z/nZ ` 2 ) unitVec ( Base ` A ) ) ` ( B ( +g ` A ) ( ( invg ` A ) ` C ) ) ) ) ( .r ` ( ( Z/nZ ` 2 ) MndRing A ) ) ( D ( +g ` ( ( Z/nZ ` 2 ) MndRing A ) ) ( 0g ` ( ( Z/nZ ` 2 ) MndRing A ) ) ) ) ( +g ` ( ( Z/nZ ` 2 ) MndRing A ) ) ( ( ( Z/nZ ` 2 ) unitVec ( Base ` A ) ) ` B ) ) e. ( Base ` ( ( Z/nZ ` 2 ) MndRing A ) ) ) $=
    ( cgrp wcel cbs cfv wa c2 czn cmnring co cur cminusg cplusg cuvc c0g cmulr id simpld rwone eqid grpidcld rwel eqeltrd simprd grpinvcld gwcl rwadd rwzero rwmul ) AEFZBAGHZFZIZCUNFZIZDJKHZALMZGHZFZIZUTNHZBCAOHZHZAPHZMZUSUNQMZHZUTPHZMZDUTRHZVKMZUTSHMABVIHVCUMUOVCUPUQVCURVBVCTZUAZUAZUAZVCVLAVNVRVCVDAVJVRVCVDARHZVIHVAVCAVRUBVCVSAVRVCUNAVSUNUCZVSUCVRUDUEUFVCVHAVRVCABVFVRVCUMUOVQUGZVCUNAVECVTVEUCVRVCUPUQVPUGUHUIUEUJVCDAVMVRVCURVBVOUGVCAVRUKUJULVCBAVRWAUEUJ $.
$}
