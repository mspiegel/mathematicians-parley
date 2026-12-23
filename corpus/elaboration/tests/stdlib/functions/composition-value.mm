$( tests/stdlib/functions/composition-value, elaborated from tests/stdlib/functions.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.stdlib.functions.composition-value $p |- ( ( ( ( ( ( A e. _V /\ B e. _V ) /\ C e. _V ) /\ D : A --> B ) /\ E : B --> C ) /\ F e. A ) -> ( ( E o. D ) ` F ) = ( E ` ( D ` F ) ) ) $=
    ( cvv wcel wa wf ccom cfv wceq simpl simpr syl jca fvco3 ) AGHZBGHZIZCGHZIZABDJZIZBCEJZIZFAHZIZUDUHIFEDKLFDLELMUIUDUHUIUGUDUGUHNUGUEUDUEUFNUCUDOPPUGUHOQABFEDRP $.
$}
