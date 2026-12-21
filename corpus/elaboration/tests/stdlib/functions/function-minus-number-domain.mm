$( tests/stdlib/functions/function-minus-number-domain, elaborated from tests/stdlib/functions.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/proved.mm $]

${
  tests.stdlib.functions.function-minus-number-domain $p |- ( ( ( A e. _V /\ B : A --> RR ) /\ C e. RR ) -> dom ( B oF - ( dom B X. { C } ) ) = dom B ) $=
    ( cvv wcel cr wf wa w3a cdm csn cxp cmin cof co wceq simpl id syl simpr 3jca gofcdm2 ) ADEZAFBGZHZCFEZHZUCUDUFIBBJZCKLMNOJUHPUGUCUDUFUGUEUCUEUFQZUEUCUCUCUDQUCRSSUGUEUDUIUCUDTSUEUFTUAACMBDUBS $.
$}
