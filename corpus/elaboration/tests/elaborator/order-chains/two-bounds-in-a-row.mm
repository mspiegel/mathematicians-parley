$( tests/elaborator/order-chains/two-bounds-in-a-row, elaborated from tests/elaborator/order-chains.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.elaborator.order-chains.two-bounds-in-a-row $p |- ( ( ( ( ( A e. RR /\ B e. RR ) /\ C e. RR ) /\ A <_ B ) /\ B <_ C ) -> A <_ C ) $=
    ( cr wcel wa cle wbr cxr simpl simpr syl lerelxr brel simpld simprd xrletrd ) ADEZBDEZFZCDEZFZABGHZFZBCGHZFZABCUFAIEZBIEZUFUCUGUHFZUFUDUCUDUEJZUBUCKZLZABIIGMNZLZOUFUGUHUNPUFUHCIEZUFUEUHUOFUDUEKZBCIIGMNLPULUPQ $.
$}
