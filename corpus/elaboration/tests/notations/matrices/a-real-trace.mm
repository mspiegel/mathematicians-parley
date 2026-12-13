$( tests/notations/matrices/a-real-trace, elaborated from tests/notations/matrices.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/proved.mm $]

${
  $d A u $.
  $d B u $.
  tests.notations.matrices.a-real-trace $p |- ( ( A e. NN /\ B e. ( RR ^m ( ( 1 ... A ) X. ( 1 ... A ) ) ) ) -> ( sum_ u e. ( 1 ... A ) ( u B u ) x. sum_ u e. ( 1 ... A ) ( u B u ) ) e. RR ) $=
    ( cn wcel cr c1 cfz co cxp cmap wa cv csu cfn fzfid simpr gmtrcl syl2anc remulcld ) BDEZCFGBHIZUBJZKIZEZLZUBAMZUGCIZANZUIUFUBOEZUEUIFEZUFGBPZUAUEQZAUBCRZSZUOT $.
$}
