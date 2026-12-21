$( tests/stdlib/continuity/a-cube-is-continuous, elaborated from tests/stdlib/continuity.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/continuity/continuous-power.mm $]

${
  $d c j k m p x y $.
  $d A c j k m p x y $.
  tests.stdlib.continuity.a-cube-is-continuous $p |- ( A e. ~P RR -> ( A C_ dom ( y e. A |-> ( y ^ 3 ) ) /\ A. c e. A A. k e. RR ( 0 < k -> E. m e. RR ( 0 < m /\ A. x e. A ( ( abs ` ( x - c ) ) < m -> ( abs ` ( ( ( y e. A |-> ( y ^ 3 ) ) ` x ) - ( ( y e. A |-> ( y ^ 3 ) ) ` c ) ) ) < k ) ) ) ) ) $=
    ( cr cpw wcel vj cv c3 cexp co cmpt cdm wss cc0 clt wbr cmin cabs cfv wi wral wa wrex cn0 id 3nn0 a1i jca stdlib.continuity.continuous-power syl wceq oveq1d cbvmptv dmeqd sseq2d wb vp fveq1i oveq1i oveq2i eqtri fveq2i breq1i imbi2i ralbii anbi2i rexbii bitri anbi12d mpbid ) CGHZIZCJCJKZLMNZOZPZQZRDKZSTZREKZSTZAKZFKZUANZUBUCZWDSTZWFVSUCZWGVSUCZUANZUBUCZWBSTZUDZACUEZUFZEGUGZUDZDGUEZFCUEZUFZCBCBKZLMNZOZPZQZWCWEWJWFXFUCZWGXFUCZUANZUBUCZWBSTZUDZACUEZUFZEGUGZUDZDGUEZFCUEZUFVPVPLUHIZUFXCVPVPYAVPUIYAVPUJUKULACLJDEFUMUNVPWAXHXBXTVPVTXGCVPVSXFVSXFUOVPJBCVRXEVQXDUOZVQXDLMYBUIUPUQUKURUSXBXTUTVPXBWCWEWJWFVACVAKZLMNZOZUCZWGYEUCZUANZUBUCZWBSTZUDZACUEZUFZEGUGZUDZDGUEZFCUEXTXAYPFCWTYODGWSYNWCWRYMEGWQYLWEWPYKACWOYJWJWNYIWBSWMYHUBWMYFWLUANYHWKYFWLUAWFVSYEJVACVRYDVQYCUOZVQYCLMYQUIZUPZUQZVBVCWLYGYFUAWGVSYEYTVBVDVEVFVGVHVIVJVKVHVIVIYPXSFCYOXRDGYNXQWCYMXPEGYLXOWEYKXNACYJXMWJYIXLWBSYHXKUBYHXIYGUANXKYFXIYGUAWFYEXFVABCYDXEYCXDUOZYCXDLMUUAUIZUPZUQZVBVCYGXJXIUAWGYEXFUUDVBVDVEVFVGVHVIVJVKVHVIVIVLUKVMVN $.
$}
