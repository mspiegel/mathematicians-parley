$( tests/elaborator/a-function-of-three-arguments/a-map-of-three-written-short, elaborated from tests/elaborator/a-function-of-three-arguments.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  $d a b c j k m p $.
  $d A a b c j k m p $.
  tests.elaborator.a-function-of-three-arguments.a-map-of-three-written-short $p |- ( ( A e. RR /\ ( ( A ( a e. RR , b e. RR |-> ( c e. RR |-> ( ( a x. b ) + c ) ) ) 2 ) ` 1 ) = 3 ) -> ( ( A x. 2 ) + 1 ) = 3 ) $=
    ( cr wcel c1 c2 cv cmul co caddc cmpt cmpo cfv c3 wceq wa vp vm vk vj wex cvv reex a1i jca mpoexga syl elisset simpl simpr w3a id 2re mptexg 3jca oveq1d mpteq2dva oveq2d sylan9eq eqid ovmpoga fveq1d 1re ovex fvmptd3 eqtrd eqeq1d mpbid ex exlimdv mpd ) AEFZGAHBCEEDEBIZCIZJKZDIZLKZMZNZKZOZPQZRZSIZTUAEEUBETIZUAIZJKZUBIZLKZMZNZQZSUCZAHJKZGLKZPQZWEWMUDFZWOWEEUDFZWTRWSWEWTWTWTWEUEUFZXAUGTUAEEWLUDUDUHUISWMUDUJUIWEWNWRSWEWNWRWEWNRZWDWRXBWEWDWEWNUKZVNWDULUIXBWCWQPXBWCGDEWPVRLKZMZOWQXBGWBXEXBVNHEFZXEUDFZUMWBXEQXBVNXFXGXBWEVNXCWEVNVNVNWDUKVNUNUIUIXFXBUOUFXBWTXGWTXBUEUFDEXDUDUPUIUQBCAHEEVTXEWAUDVOAQZVPHQZVTDEAVPJKZVRLKZMXEXHDEVSXKXHVREFZRZVQXJVRLXMVOAVPJXMXHXHXHXLUKXHUNUIURURUSXIDEXKXDXIXLRZXJWPVRLXNVPHAJXNXIXIXIXLUKXIUNUIUTURUSVAWAVBVCUIVDXBDGXDWQEXEUDXEVBVRGQZVRGWPLXOUNUTGEFXBVEUFWQUDFXBWPGLVFUFVGVHVIVJVKVLVM $.
$}
