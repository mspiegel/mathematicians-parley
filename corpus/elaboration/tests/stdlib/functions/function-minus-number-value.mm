$( tests/stdlib/functions/function-minus-number-value, elaborated from tests/stdlib/functions.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/proved.mm $]

${
  tests.stdlib.functions.function-minus-number-value $p |- ( ( ( ( A e. _V /\ B : A --> RR ) /\ C e. RR ) /\ D e. A ) -> ( ( B oF - ( dom B X. { C } ) ) ` D ) = ( ( B ` D ) - C ) ) $=
    ( cvv wcel cr wf wa cdm csn cxp cmin cof co cfv wceq simpl id syl simpr jca gofcval2 ) AEFZAGBHZIZCGFZIZDAFZIZUFUGUIIZIDBBJCKLMNOPDBPCMOQUJUFUKUJUDUEUJUHUDUHUIRZUHUFUDUFUGRZUFUDUDUDUERUDSTTTUJUHUEULUHUFUEUMUDUEUATTUBUJUGUIUJUHUGULUFUGUATUHUIUAUBUBADCMBEUCT $.
$}
