$( tests/stdlib/graphs/walk, elaborated from tests/stdlib/graphs.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  $d i m z $.
  $d A i m z $.
  $d B i m z $.
  $d C i m z $.
  $d D i m z $.
  tests.stdlib.graphs.walk $p |- ( ( ( ( ( A e. UMGraph /\ B e. NN0 ) /\ C : ( 1 ... B ) --> dom ( iEdg ` A ) ) /\ D : ( 0 ... B ) --> ( Vtx ` A ) ) /\ A. i e. ( 1 ... B ) ( ( iEdg ` A ) ` ( C ` i ) ) = { ( D ` ( i - 1 ) ) , ( D ` i ) } ) -> A. z e. ( 1 ... B ) ( ( iEdg ` A ) ` ( C ` z ) ) = { ( D ` ( z - 1 ) ) , ( D ` z ) } ) $=
    ( cumgr wcel cn0 wa c1 cfz co ciedg cfv cdm wf cc0 cvtx cv cmin cpr wceq wral simpr wb vm id fveq2d oveq1d preq12d eqeq12d cbvralvw bitr4i a1i mpbid biid mpbird ) BGHZCIHZJZKCLMZBNOZPZDQZJZRCLMZBSOZEQZJZFTZDOZVCOZVKKUAMZEOZVKEOZUBZUCZFVBUDZJZATZDOZVCOZWAKUAMZEOZWAEOZUBZUCZAVBUDZWIVTVSWIVJVSUEVSWIUFVTVSUGTZDOZVCOZWJKUAMZEOZWJEOZUBZUCZUGVBUDWIVRWQFUGVBVKWJUCZVMWLVQWPWRVLWKVCWRVKWJDWRUHZUIUIWRVOWNVPWOWRVNWMEWRVKWJKUAWSUJUIWRVKWJEWSUIUKULUMWHWQAUGVBWAWJUCZWCWLWGWPWTWBWKVCWTWAWJDWTUHZUIUIWTWEWNWFWOWTWDWMEWTWAWJKUAXAUJUIWTWAWJEXAUIUKULUMUNUOUPWIWIUFVTWIUQUOUR $.
$}
