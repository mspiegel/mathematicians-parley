$( tests/elaborator/a-group-named-by-a-rule/elements-with-a-square-in-a-set, elaborated from tests/elaborator/a-group-named-by-a-rule.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  $d j k m t x $.
  $d A j k m t x $.
  $d B j k m t x $.
  tests.elaborator.a-group-named-by-a-rule.elements-with-a-square-in-a-set $p |- ( ( A e. Grp /\ B e. ~P ( Base ` A ) ) -> { x e. ( Base ` A ) | ( ( 2 ( .g ` A ) x ) e. B /\ ( x ( +g ` A ) ( ( invg ` A ) ` x ) ) e. B ) } C_ ( Base ` A ) ) $=
    ( cgrp wcel cbs cfv cpw wa vk cv c2 vm cmg co cminusg cplusg crab wceq wex wss cvv fvex a1i rabexg syl elisset vt ssrab2 wb vj id oveq2d eleq1d fveq2d oveq12d anbi12d cbvrabv sseq1i bitr4i mpbid simpr sseq1d bicomd bitrd ex exlimdv mpd ) BDEZCBFGZHZEZIZJKZLMKZBNGZOZCEZVOVOBPGZGZBQGZOZCEZIZMVJRZSZJTZLAKZVPOZCEZWHWHVSGZWAOZCEZIZAVJRZVJUAZVMWEUBEZWGVMVJUBEZWQWRVMBFUCUDWDMVJUBUEUFJWEUBUGUFVMWFWPJVMWFWPVMWFIZVNVJUAZWPWSWPWTWSLUHKZVPOZCEZXAXAVSGZWAOZCEZIZUHVJRZVJUAZWPXIWSXGUHVJUIUDXIWPUJWSXILUKKZVPOZCEZXJXJVSGZWAOZCEZIZUKVJRZVJUAZWPXHXQVJXGXPUHUKVJXAXJSZXCXLXFXOXSXBXKCXSXAXJLVPXSULZUMUNXSXEXNCXSXAXJXDXMWAXTXSXAXJVSXTUOUPUNUQURUSWOXQVJWNXPAUKVJWHXJSZWJXLWMXOYAWIXKCYAWHXJLVPYAULZUMZUNZYAWLXNCYAWHXJWKXMWAYBYAWHXJVSYBUOZUPZUNZUQZURZUSZUTUDVAWSWPWEVJUAZWTWPYKUJWSWPXRYKYJWEXQVJWDXPMUKVJVOXJSZVRXLWCXOYLVQXKCYLVOXJLVPYLULZUMZUNZYLWBXNCYLVOXJVTXMWAYMYLVOXJVSYMUOZUPZUNZUQZURZUSZUTUDWSWTYKWSVNWEVJVMWFVBZVCZVDVEVAWSWTYKWPUUCYKWPUJWSYKXRWPUUAYJUTUDVEVAVFVGVH $.
$}
