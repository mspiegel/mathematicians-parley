$( tests/stdlib/functions/number-times-function-domain, elaborated from tests/stdlib/functions.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/proved.mm $]

${
  tests.stdlib.functions.number-times-function-domain $p |- ( ( ( A e. _V /\ B : A --> RR ) /\ C e. RR ) -> dom ( ( dom B X. { C } ) oF x. B ) = dom B ) $=
    ( cvv wcel cr wf wa w3a cdm csn cxp cmul cof co wceq simpl id syl simpr 3jca gofcdm1 ) ADEZAFBGZHZCFEZHZUCUDUFIBJZCKLBMNOJUHPUGUCUDUFUGUEUCUEUFQZUEUCUCUCUDQUCRSSUGUEUDUIUCUDTSUEUFTUAACMBDUBS $.
$}
