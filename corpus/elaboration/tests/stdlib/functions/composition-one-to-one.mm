$( tests/stdlib/functions/composition-one-to-one, elaborated from tests/stdlib/functions.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.stdlib.functions.composition-one-to-one $p |- ( ( ( ( ( A e. _V /\ B e. _V ) /\ C e. _V ) /\ ( D : A --> B /\ D : A -1-1-> B ) ) /\ ( E : B --> C /\ E : B -1-1-> C ) ) -> ( E o. D ) : A -1-1-> C ) $=
    ( cvv wcel wa wf wf1 ccom simpr syl simpl jca f1co ) AFGZBFGZHZCFGZHZABDIZABDJZHZHZBCEIZBCEJZHZHZUGUCHACEDKJUIUGUCUIUHUGUEUHLUFUGLMUIUDUCUIUEUDUEUHNUAUDLMUBUCLMOABCEDPM $.
$}
