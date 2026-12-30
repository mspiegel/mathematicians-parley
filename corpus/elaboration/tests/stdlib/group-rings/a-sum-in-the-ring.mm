$( tests/stdlib/group-rings/a-sum-in-the-ring, elaborated from tests/stdlib/group-rings.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/proved.mm $]

${
  tests.stdlib.group-rings.a-sum-in-the-ring $p |- ( ( ( A e. Grp /\ B e. ( Base ` A ) ) /\ C e. ( Base ` ( ( Z/nZ ` 2 ) MndRing A ) ) ) -> ( ( ( ( 1r ` ( ( Z/nZ ` 2 ) MndRing A ) ) ( +g ` ( ( Z/nZ ` 2 ) MndRing A ) ) ( ( ( Z/nZ ` 2 ) unitVec ( Base ` A ) ) ` B ) ) ( .r ` ( ( Z/nZ ` 2 ) MndRing A ) ) C ) ( +g ` ( ( Z/nZ ` 2 ) MndRing A ) ) ( 0g ` ( ( Z/nZ ` 2 ) MndRing A ) ) ) e. ( Base ` ( ( Z/nZ ` 2 ) MndRing A ) ) ) $=
    ( cgrp wcel cbs cfv wa c2 czn cmnring co cur cuvc cplusg cmulr c0g w3a simpl id syl wceq gronecl grone jca simpr grel 3jca gradd grmul grzero ) ADEZBAFGZEZHZCIJGZAKLZFGZEZHZULUQMGZBUPUMNLZGZUQOGZLZCUQPGZLZUREZUQQGZUREZRVGVIVDLUREUTULVHVJUTUOULUOUSSZUOULULULUNSZULTZUAZUAZUTULVEUREZUSRVHUTULVPUSVOUTULVAUREZVCUREZRVPUTULVQVRVOUTVQVAAQGZVBGZUBZHVQUTVQWAUTULVQVOAUCUAUTULWAVOAUDUAUEVQWASUAUTUOVRUTULUNVOUTUOUNVKULUNUFUAUEBAUGUAUHVAAVCUIUAUOUSUFUHVEACUJUAUTULVJVOAUKUAUHVGAVIUIUA $.
$}
