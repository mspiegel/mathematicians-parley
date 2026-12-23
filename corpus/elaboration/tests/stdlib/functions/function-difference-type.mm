$( tests/stdlib/functions/function-difference-type, elaborated from tests/stdlib/functions.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/functions/function-difference-type.mm $]

${
  tests.stdlib.functions.function-difference-type $p |- ( ( ( ( A e. ~P RR /\ B e. ~P RR ) /\ C : A --> RR ) /\ D : B --> RR ) -> ( C oF - D ) : ( A i^i B ) --> RR ) $=
    ( cr cpw wcel wa wf cin cmin cof co simpl id syl simpr jca stdlib.functions.function-difference-type ) AEFZGZBTGZHZAECIZHZBEDIZHZUGABJECDKLMIUGUEUFUGUCUDUGUAUBUGUEUAUEUFNZUEUCUAUCUDNZUCUAUAUAUBNUAOPPPUGUEUBUHUEUCUBUIUAUBQPPRUGUEUDUHUCUDQPRUEUFQRABCDSP $.
$}
