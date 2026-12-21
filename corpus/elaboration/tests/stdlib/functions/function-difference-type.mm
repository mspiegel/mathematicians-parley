$( tests/stdlib/functions/function-difference-type, elaborated from tests/stdlib/functions.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/functions/function-difference-type.mm $]

${
  tests.stdlib.functions.function-difference-type $p |- ( ( ( ( A e. ~P RR /\ B e. ~P RR ) /\ C : A --> RR ) /\ D : B --> RR ) -> ( C oF - D ) : ( A i^i B ) --> RR ) $=
    ( cr cpw wcel wa wf cin cmin cof co simpl id syl simpr jca stdlib.functions.function-difference-type ) AEFZGZBTGZHZAECIZHZBEDIZHZUGABJECDKLMIUGUEUFUGUCUDUGUAUBUGUEUAUEUFNZUEUCUAUCUDNZUCUAUAUAUBNUAOPPPUGUEUBUHUEUCUBUIUAUBQPPRUGUEUDUHUCUDQPRUEUFQRABCDSP $.
$}
