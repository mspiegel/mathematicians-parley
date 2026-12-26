$( tests/stdlib/functions/composition-function, elaborated from tests/stdlib/functions.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.stdlib.functions.composition-function $p |- ( ( ( ( ( A e. _V /\ B e. _V ) /\ C e. _V ) /\ D : A --> B ) /\ E : B --> C ) -> ( E o. D ) : A --> C ) $=
    ( cvv wcel wa wf ccom simpr simpl syl jca fco ) AFGZBFGZHZCFGZHZABDIZHZBCEIZHZUCUAHACEDJIUDUCUAUBUCKUDUBUAUBUCLTUAKMNABCEDOM $.
$}
