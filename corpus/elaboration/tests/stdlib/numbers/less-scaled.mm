$( tests/stdlib/numbers/less-scaled, elaborated from tests/stdlib/numbers.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.stdlib.numbers.less-scaled $p |- ( ( ( ( A e. RR /\ B e. RR ) /\ C e. RR ) /\ 0 < C ) -> ( A < B <-> ( C x. A ) < ( C x. B ) ) ) $=
    ( cr wcel wa cc0 clt wbr w3a cmul co wb simpl id syl simpr jca 3jca ltmul2 ) ADEZBDEZFZCDEZFZGCHIZFZUAUBUDUFFZJABHICAKLCBKLHIMUGUAUBUHUGUEUAUEUFNZUEUCUAUCUDNZUCUAUAUAUBNUAOPPPUGUEUBUIUEUCUBUJUAUBQPPUGUDUFUGUEUDUIUCUDQPUEUFQRSABCTP $.
$}
