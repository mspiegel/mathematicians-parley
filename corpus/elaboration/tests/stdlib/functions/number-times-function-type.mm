$( tests/stdlib/functions/number-times-function-type, elaborated from tests/stdlib/functions.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/functions/number-times-function-type.mm $]

${
  tests.stdlib.functions.number-times-function-type $p |- ( ( ( A e. ~P RR /\ B : A --> RR ) /\ C e. RR ) -> ( ( dom B X. { C } ) oF x. B ) : A --> RR ) $=
    ( cr cpw wcel wf wa cdm csn cxp cmul cof co simpl id syl simpr jca stdlib.functions.number-times-function-type ) ADEZFZADBGZHZCDFZHZUFADBICJKBLMNGUFUDUEUFUBUCUFUDUBUDUEOZUDUBUBUBUCOUBPQQUFUDUCUGUBUCRQSUDUERSABCTQ $.
$}
