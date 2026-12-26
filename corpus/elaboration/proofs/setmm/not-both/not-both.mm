$( proofs/setmm/not-both/not-both, elaborated from proofs/setmm/not-both.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  proofs.setmm.not-both.not-both $p |- ( ( A e. RR /\ B e. RR ) -> ( -. ( A = 0 /\ B = 0 ) <-> ( -. A = 0 \/ -. B = 0 ) ) ) $=
    ( cr wcel wa cc0 wceq wn wo simpr ioran sylib simpld simprd jca simpl syl notnotr pm2.21dd ex pm2.18d pm2.01d mpjaodan impbida ) ACDZBCDZEZAFGZBFGZEZHZUHHZUIHZIZUGUKEZUNUOUNHZUNUOUPEZUJUNUQUHUIUQULHZUHUQURUMHZEZURUQURUSUQURUSUQUPUTUOUPJZULUMKZLZMZUQURUSVCNZOZURUSPQUHRQUQUSUIUQUTUSVFURUSJQUIRQOUQUOUKUOUPPUGUKJQSTUAUGUNEZULUKUMVGULEZUJVHUJUKVHUJEZUHUKVIUJUHVHUJJUHUIPQVIVHULVHUJPVGULJQSTUBVGUMEZUJVJUJUKVJUJEZUIUKVKUJUIVJUJJUHUIJQVKVJUMVJUJPVGUMJQSTUBUGUNJUCUD $.
$}
