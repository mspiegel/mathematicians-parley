$( tests/elaborator/reading-defines/a-define-applied-in-a-transitivity-chain, elaborated from tests/elaborator/reading-defines.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  $d k m $.
  $d A k m $.
  $d B k m $.
  $d C k m $.
  tests.elaborator.reading-defines.a-define-applied-in-a-transitivity-chain $p |- ( ( ( ( ( A e. NN /\ B e. RR ) /\ C e. RR ) /\ B < ( A + 1 ) ) /\ ( A + 1 ) < C ) -> B < C ) $=
    ( cn wcel cr wa c1 caddc co clt wbr vk cv vm cmpt wceq wex cvv nnex a1i mptexg syl elisset simpl simpr id nnre 1re readdcld cfv eqid oveq1d ovex fvmptd3 eqcomd breq2d fveq1d bicomd bitrd mpbid eqtrd breqtrd lttrd ex exlimdv mpd ) ADEZBFEZGZCFEZGZBAHIJZKLZGZVMCKLZGZMNZODONZHIJZPZQZMRZBCKLZVQWASEZWCVQDSEZWEWFVQTUAODVTSUBUCMWASUDUCVQWBWDMVQWBWDVQWBGZBVMCWGVQVIVQWBUEZVQVOVIVOVPUEZVOVLVIVLVNUEZVLVJVIVJVKUEZVHVIUFUCUCUCUCWGAHWGVHAFEWGVQVHWHVQVOVHWIVOVLVHWJVLVJVHWKVJVHVHVHVIUEZVHUGZUCZUCZUCZUCZUCZAUHUCHFEWGUIUAUJWGVQVKWHVQVOVKWIVOVLVKWJVJVKUFUCUCUCWGBAVRUKZVMKWGVNBWSKLZWGVQVNWHVQVOVNWIVLVNUFUCUCWGVNBAWAUKZKLZWTWGVMXABKWGXAVMWGOAVTVMDWASWAULZVSAQZVSAHIXDUGZUMZWRVMSEZWGAHIUNZUAZUOZUPUQWGWTXBWGWSXABKWGAVRWAVQWBUFZURZUQUSUTVAWGWSXAVMXLXJVBVCWGVQVPWHVOVPUFUCVDVEVFVG $.
$}
