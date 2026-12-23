$( tests/elaborator/a-proof-block-ending-impossible/nothing-below-one-is-two, elaborated from tests/elaborator/a-proof-block-ending-impossible.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  $d k m x $.
  tests.elaborator.a-proof-block-ending-impossible.nothing-below-one-is-two $p |- A. x e. RR ( ( x <_ 1 /\ x = 2 ) -> x = 5 ) $=
    ( cv c1 cle wbr c2 wceq wa c5 wi cr wral wtru vm wcel simpr simpld syl breq1d mpbid clt wn 1lt2 a1i 1re 2re ltnled pm2.21dd ex ralrimiva wb vk id eqeq1d anbi12d imbi12d cbvralvw bitr4i mptru ) ABZCDEZUTFGZHZUTIGZJZAKLZMNBZCDEZVGFGZHZVGIGZJZNKLZVFMVLNKMVGKOZHZVJVKVOVJHZFCDEZVKVPVHVQVPVHVIVOVJPZQVPVGFCDVPVJVIVRVHVIPRSTVPCFUAEZVQUBVSVPUCUDVPCFCKOVPUEUDFKOVPUFUDUGTUHUIUJVMVFUKMVMULBZCDEZVTFGZHZVTIGZJZULKLVFVLWENULKVGVTGZVJWCVKWDWFVHWAVIWBWFVGVTCDWFUMZSWFVGVTFWGUNUOWFVGVTIWGUNUPUQVEWEAULKUTVTGZVCWCVDWDWHVAWAVBWBWHUTVTCDWHUMZSWHUTVTFWIUNUOWHUTVTIWIUNUPUQURUDTUS $.
$}
