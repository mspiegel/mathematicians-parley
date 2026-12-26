$( tests/notations/matrices/a-real-trace, elaborated from tests/notations/matrices.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/proved.mm $]

${
  $d A u $.
  $d B u $.
  tests.notations.matrices.a-real-trace $p |- ( ( A e. NN /\ B e. ( RR ^m ( ( 1 ... A ) X. ( 1 ... A ) ) ) ) -> ( sum_ u e. ( 1 ... A ) ( u B u ) x. sum_ u e. ( 1 ... A ) ( u B u ) ) e. RR ) $=
    ( cn wcel cr c1 cfz co cxp cmap wa cv csu cfn fzfid simpr gmtrcl syl2anc remulcld ) BDEZCFGBHIZUBJZKIZEZLZUBAMZUGCIZANZUIUFUBOEZUEUIFEZUFGBPZUAUEQZAUBCRZSZUOT $.
$}
