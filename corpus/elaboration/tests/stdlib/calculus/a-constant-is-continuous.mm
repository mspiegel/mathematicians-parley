$( tests/stdlib/calculus/a-constant-is-continuous, elaborated from tests/stdlib/calculus.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/proved.mm $]

${
  $d k m x y $.
  $d A k m x y $.
  $d B k m x y $.
  tests.stdlib.calculus.a-constant-is-continuous $p |- ( ( ( A e. ~P RR /\ B : A --> RR ) /\ A. y e. A ( B ` y ) = 5 ) -> ( B |` A ) e. ( A -cn-> RR ) ) $=
    ( cr cpw wcel wf wa cv cfv c5 wceq wral vm wss simpl id syl wi elpwi a1i mpd 5re simpr vx wb fveq2d eqeq1d cbvralvw bitri mpbid vk gcncfconstres ) BDEZFZBDCGZHZAIZCJZKLZABMZHZNKBCVBUOBDOZVBUQUOUQVAPZUQUOUOUOUPPUOQRRUOVCSVBBDTUAUBKDFVBUCUAVBUQUPVDUOUPUDRVBUEIZCJZKLZUEBMZNIZCJZKLZNBMZVBVAVHUQVAUDVAVHUFVBVAVLVHUTVKANBURVILZUSVJKVMURVICVMQUGUHUIVKVGNUEBVIVELZVJVFKVNVIVECVNQUGUHUIUJUAUKVHVLUFVBVHULIZCJZKLZULBMVLVGVQUEULBVEVOLZVFVPKVRVEVOCVRQUGUHUIVQVKULNBVOVILZVPVJKVSVOVICVSQUGUHUIUJUAUKUM $.
$}
