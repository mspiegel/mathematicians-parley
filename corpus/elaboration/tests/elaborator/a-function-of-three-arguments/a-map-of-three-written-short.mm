$( tests/elaborator/a-function-of-three-arguments/a-map-of-three-written-short, elaborated from tests/elaborator/a-function-of-three-arguments.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/definitions.mm $]

${
  $d a b c j k m p $.
  $d A a b c j k m p $.
  tests.elaborator.a-function-of-three-arguments.a-map-of-three-written-short $p |- ( ( A e. RR /\ ( ( A ( a e. RR , b e. RR |-> ( c e. RR |-> ( ( a x. b ) + c ) ) ) 2 ) ` 1 ) = 3 ) -> ( ( A x. 2 ) + 1 ) = 3 ) $=
    ( cr wcel c1 c2 cv cmul co caddc cmpt cmpo cfv c3 wceq wa vp vm vk vj wex cvv reex a1i jca mpoexga syl elisset simpl simpr w3a id 2re mptexg 3jca oveq1d mpteq2dva oveq2d sylan9eq eqid ovmpoga fveq1d 1re ovex fvmptd3 eqtrd eqeq1d mpbid ex exlimdv mpd ) AEFZGAHBCEEDEBIZCIZJKZDIZLKZMZNZKZOZPQZRZSIZTUAEEUBETIZUAIZJKZUBIZLKZMZNZQZSUCZAHJKZGLKZPQZWEWMUDFZWOWEEUDFZWTRWSWEWTWTWTWEUEUFZXAUGTUAEEWLUDUDUHUISWMUDUJUIWEWNWRSWEWNWRWEWNRZWDWRXBWEWDWEWNUKZVNWDULUIXBWCWQPXBWCGDEWPVRLKZMZOWQXBGWBXEXBVNHEFZXEUDFZUMWBXEQXBVNXFXGXBWEVNXCWEVNVNVNWDUKVNUNUIUIXFXBUOUFXBWTXGWTXBUEUFDEXDUDUPUIUQBCAHEEVTXEWAUDVOAQZVPHQZVTDEAVPJKZVRLKZMXEXHDEVSXKXHVREFZRZVQXJVRLXMVOAVPJXMXHXHXHXLUKXHUNUIURURUSXIDEXKXDXIXLRZXJWPVRLXNVPHAJXNXIXIXIXLUKXIUNUIUTURUSVAWAVBVCUIVDXBDGXDWQEXEUDXEVBVRGQZVRGWPLXOUNUTGEFXBVEUFWQUDFXBWPGLVFUFVGVHVIVJVKVLVM $.
$}
