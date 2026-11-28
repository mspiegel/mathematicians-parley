$( tests/stdlib/reasoning/iff-both-false, elaborated from tests/stdlib/reasoning.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/definitions.mm $]

${
  tests.stdlib.reasoning.iff-both-false $p |- ( ( ( A e. RR /\ -. A = 0 ) /\ -. A < 0 ) -> ( A = 0 <-> A < 0 ) ) $=
    ( cr wcel cc0 wceq wn wa clt wbr wne simpl simpr syl wb df-ne a1i bicomd mpbid 2falsed ) ABCZADEZFZGZADHIZFZGZUAUDUFADJZUBUFUBUGUFUCUBUCUEKTUBLMUFUGUBUGUBNZUFADOZPZQRUJRUCUELS $.
$}
