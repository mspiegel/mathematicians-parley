$( tests/elaborator/relations-written-the-other-way/a-direction-ending-turned, elaborated from tests/elaborator/relations-written-the-other-way.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.elaborator.relations-written-the-other-way.a-direction-ending-turned $p |- ( ( ( A e. RR /\ B e. RR ) /\ C e. RR ) -> ( ( ( A = 0 /\ B = 0 ) -> C = 0 ) <-> ( A = 0 -> ( B = 0 -> C = 0 ) ) ) ) $=
    ( cr wcel wa cc0 wceq wi simpr eqcomd simpl syl wb eqcom a1i mpbid jca bicomd imbi2d mpd syldan ex impbida ) ADEZBDEZFZCDEZFZAGHZBGHZFZCGHZIZUJUKUMIZIZUIUNFZUJUOUQUJGAHZUOUQUJFAGUQUJJKUQURFZUKUMUSUKGBHZUMUSUKFBGUSUKJKUSUTFZGCVAULGCHZVAUJUKVAURUJVAUSURUSUTLZUQURJMURUJNVAGAOPQVAUTUKUSUTJUTUKNVAGBOPQRVAUNULVBIVAUSUNVCUSUQUNUQURLUIUNJMMVAUMVBULVAVBUMVBUMNZVAGCOZPSTQUAKUBUCUBUCUIUPFZULUMVFULFZGCVGUKVBVGULUKVFULJZUJUKJMVGUOUKVBIVGUJUOVGULUJVHUJUKLMVGVFUPVFULLUIUPJMUAVGUMVBUKVGVBUMVDVGVEPSTQUAKUCUD $.
$}
