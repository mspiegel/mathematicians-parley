$( tests/stdlib/functions/function-minus-number-type, elaborated from tests/stdlib/functions.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/functions/function-minus-number-type.mm $]

${
  tests.stdlib.functions.function-minus-number-type $p |- ( ( ( A e. ~P RR /\ B : A --> RR ) /\ C e. RR ) -> ( B oF - ( dom B X. { C } ) ) : A --> RR ) $=
    ( cr cpw wcel wf wa cdm csn cxp cmin cof co simpl id syl simpr jca stdlib.functions.function-minus-number-type ) ADEZFZADBGZHZCDFZHZUFADBBICJKLMNGUFUDUEUFUBUCUFUDUBUDUEOZUDUBUBUBUCOUBPQQUFUDUCUGUBUCRQSUDUERSABCTQ $.
$}
