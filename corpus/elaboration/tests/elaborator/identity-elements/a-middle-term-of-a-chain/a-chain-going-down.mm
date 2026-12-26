$( tests/elaborator/identity-elements/a-middle-term-of-a-chain/a-chain-going-down, elaborated from tests/elaborator/identity-elements/a-middle-term-of-a-chain.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.elaborator.identity-elements.a-middle-term-of-a-chain.a-chain-going-down $p |- ( ( ( ( ( A e. RR /\ B e. RR ) /\ C e. RR ) /\ B < A ) /\ C <_ ( B + 0 ) ) -> C < A ) $=
    ( cr wcel wa clt wbr cc0 caddc co cle simpl simpr syl id cc wceq recn addrid breqtrd lelttrd ) ADEZBDEZFZCDEZFZBAGHZFZCBIJKZLHZFZCBAULUIUFUIUKMZUIUGUFUGUHMZUEUFNOOULUIUDUMUIUGUDUNUGUEUDUEUFMZUCUDNZOZOZOZULUIUCUMUIUGUCUNUGUEUCUOUEUCUCUCUDMUCPOOOOULCUJBLUIUKNULBQEZUJBRULUDUTUSBSOBTOUAULUIUHUMUGUHNOUB $.
$}
