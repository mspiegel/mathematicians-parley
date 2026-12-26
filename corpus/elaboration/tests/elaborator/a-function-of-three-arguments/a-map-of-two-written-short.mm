$( tests/elaborator/a-function-of-three-arguments/a-map-of-two-written-short, elaborated from tests/elaborator/a-function-of-three-arguments.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  $d a b j k m p $.
  $d A a b j k m p $.
  tests.elaborator.a-function-of-three-arguments.a-map-of-two-written-short $p |- ( ( A e. RR /\ ( A ( a e. RR , b e. RR |-> ( a + b ) ) 1 ) = 3 ) -> ( A ( a e. RR , b e. RR |-> ( a + b ) ) 1 ) = 3 ) $=
    ( cr wcel c1 cv caddc co cmpo c3 wceq wa vp vm vk vj cmul cmpt wex cvv reex a1i jca mpoexga syl elisset simpl simpr ex exlimdv mpd ) ADEZAFBCDDBGZCGZHIZJZIZKLZMZNGZOPDDQDOGZPGZRIZQGZHIZSZJZLZNTZUSUTVHUAEZVJUTDUAEZVLMVKUTVLVLVLUTUBUCZVMUDOPDDVGUAUAUEUFNVHUAUGUFUTVIUSNUTVIUSUTVIMUTUSUTVIUHUMUSUIUFUJUKUL $.
$}
