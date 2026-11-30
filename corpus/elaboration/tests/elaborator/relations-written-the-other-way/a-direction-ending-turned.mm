$( tests/elaborator/relations-written-the-other-way/a-direction-ending-turned, elaborated from tests/elaborator/relations-written-the-other-way.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/definitions.mm $]

${
  tests.elaborator.relations-written-the-other-way.a-direction-ending-turned $p |- ( ( ( A e. RR /\ B e. RR ) /\ C e. RR ) -> ( ( ( A = 0 /\ B = 0 ) -> C = 0 ) <-> ( A = 0 -> ( B = 0 -> C = 0 ) ) ) ) $=
    ( cr wcel wa cc0 wceq wi simpr eqcomd simpl syl wb eqcom a1i mpbid jca bicomd imbi2d mpd syldan ex impbida ) ADEZBDEZFZCDEZFZAGHZBGHZFZCGHZIZUJUKUMIZIZUIUNFZUJUOUQUJGAHZUOUQUJFAGUQUJJKUQURFZUKUMUSUKGBHZUMUSUKFBGUSUKJKUSUTFZGCVAULGCHZVAUJUKVAURUJVAUSURUSUTLZUQURJMURUJNVAGAOPQVAUTUKUSUTJUTUKNVAGBOPQRVAUNULVBIVAUSUNVCUSUQUNUQURLUIUNJMMVAUMVBULVAVBUMVBUMNZVAGCOZPSTQUAKUBUCUBUCUIUPFZULUMVFULFZGCVGUKVBVGULUKVFULJZUJUKJMVGUOUKVBIVGUJUOVGULUJVHUJUKLMVGVFUPVFULLUIUPJMUAVGUMVBUKVGVBUMVDVGVEPSTQUAKUCUD $.
$}
