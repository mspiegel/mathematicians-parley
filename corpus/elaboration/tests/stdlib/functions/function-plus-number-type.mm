$( tests/stdlib/functions/function-plus-number-type, elaborated from tests/stdlib/functions.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/functions/function-plus-number-type.mm $]

${
  tests.stdlib.functions.function-plus-number-type $p |- ( ( ( A e. ~P RR /\ B : A --> RR ) /\ C e. RR ) -> ( B oF + ( dom B X. { C } ) ) : A --> RR ) $=
    ( cr cpw wcel wf wa cdm csn cxp caddc cof co simpl id syl simpr jca stdlib.functions.function-plus-number-type ) ADEZFZADBGZHZCDFZHZUFADBBICJKLMNGUFUDUEUFUBUCUFUDUBUDUEOZUDUBUBUBUCOUBPQQUFUDUCUGUBUCRQSUDUERSABCTQ $.
$}
