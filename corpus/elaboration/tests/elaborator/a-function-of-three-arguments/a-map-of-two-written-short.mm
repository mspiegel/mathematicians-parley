$( tests/elaborator/a-function-of-three-arguments/a-map-of-two-written-short, elaborated from tests/elaborator/a-function-of-three-arguments.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/definitions.mm $]

${
  $d a b j k m p $.
  $d A a b j k m p $.
  tests.elaborator.a-function-of-three-arguments.a-map-of-two-written-short $p |- ( ( A e. RR /\ ( A ( a e. RR , b e. RR |-> ( a + b ) ) 1 ) = 3 ) -> ( A ( a e. RR , b e. RR |-> ( a + b ) ) 1 ) = 3 ) $=
    ( cr wcel c1 cv caddc co cmpo c3 wceq wa vp vm vk vj cmul cmpt wex cvv reex a1i jca mpoexga syl elisset simpl simpr ex exlimdv mpd ) ADEZAFBCDDBGZCGZHIZJZIZKLZMZNGZOPDDQDOGZPGZRIZQGZHIZSZJZLZNTZUSUTVHUAEZVJUTDUAEZVLMVKUTVLVLVLUTUBUCZVMUDOPDDVGUAUAUEUFNVHUAUGUFUTVIUSNUTVIUSUTVIMUTUSUTVIUHUMUSUIUFUJUKUL $.
$}
