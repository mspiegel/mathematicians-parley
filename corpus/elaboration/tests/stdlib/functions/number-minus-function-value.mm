$( tests/stdlib/functions/number-minus-function-value, elaborated from tests/stdlib/functions.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/proved.mm $]

${
  tests.stdlib.functions.number-minus-function-value $p |- ( ( ( ( A e. _V /\ B : A --> RR ) /\ C e. RR ) /\ D e. A ) -> ( ( ( dom B X. { C } ) oF - B ) ` D ) = ( C - ( B ` D ) ) ) $=
    ( cvv wcel cr wf wa cdm csn cxp cmin cof co cfv wceq simpl id syl simpr jca gofcval1 ) AEFZAGBHZIZCGFZIZDAFZIZUFUGUIIZIDBJCKLBMNOPCDBPMOQUJUFUKUJUDUEUJUHUDUHUIRZUHUFUDUFUGRZUFUDUDUDUERUDSTTTUJUHUEULUHUFUEUMUDUEUATTUBUJUGUIUJUHUGULUFUGUATUHUIUAUBUBADCMBEUCT $.
$}
