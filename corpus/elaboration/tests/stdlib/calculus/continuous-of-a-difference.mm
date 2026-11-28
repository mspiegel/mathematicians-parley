$( tests/stdlib/calculus/continuous-of-a-difference, elaborated from tests/stdlib/calculus.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/proved.mm $]

${
  $d k m x $.
  $d A k m x $.
  $d B k m x $.
  $d C k m x $.
  tests.stdlib.calculus.continuous-of-a-difference $p |- ( ( ( ( ( ( A : RR --> RR /\ ( A |` RR ) e. ( RR -cn-> RR ) ) /\ B : RR --> RR ) /\ ( B |` RR ) e. ( RR -cn-> RR ) ) /\ C : RR --> RR ) /\ A. x e. RR ( C ` x ) = ( ( A ` x ) - ( B ` x ) ) ) -> ( C |` RR ) e. ( RR -cn-> RR ) ) $=
    ( cr wf cres ccncf co wcel wa cv cfv cmin wceq wral vm cpw wss cvv reex a1i ssid jca gsspw syl wi elpwi mpd simpl simpr id wb vk fveq2d oveq12d eqeq12d cbvralvw bitri mpbid gcncfsubres ) EEBFZBEGZEEHIZJZKZEECFZKZCEGZVDJZKZEEDFZKZALZDMZVNBMZVNCMZNIZOZAEPZKZQEBCDWAEERZJZEESZWAETJZWDKWCWAWEWDWEWAUAUBWDWAEUCUBUDEETUEUFWCWDUGWAEEUHUBUIWAVMVLVMVTUJZVKVLUKUFWAVMVBWFVMVKVBVKVLUJZVKVHVBVHVJUJZVHVFVBVFVGUJZVFVBVBVBVEUJVBULUFUFUFUFUFWAVMVGWFVMVKVGWGVKVHVGWHVFVGUKUFUFUFWAVTQLZDMZWJBMZWJCMZNIZOZQEPZVMVTUKVTWPUMWAVTUNLZDMZWQBMZWQCMZNIZOZUNEPWPVSXBAUNEVNWQOZVOWRVRXAXCVNWQDXCULZUOXCVPWSVQWTNXCVNWQBXDUOXCVNWQCXDUOUPUQURXBWOUNQEWQWJOZWRWKXAWNXEWQWJDXEULZUOXEWSWLWTWMNXEWQWJBXFUOXEWQWJCXFUOUPUQURUSUBUTWAVMVEWFVMVKVEWGVKVHVEWHVHVFVEWIVBVEUKUFUFUFUFWAVMVJWFVMVKVJWGVHVJUKUFUFVA $.
$}
