$( tests/elaborator/transitivity/a-chain-cited-in-its-own-order, elaborated from tests/elaborator/transitivity.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.elaborator.transitivity.a-chain-cited-in-its-own-order $p |- ( ( ( ( ( A e. RR /\ B e. RR ) /\ C e. RR ) /\ B < C ) /\ A <_ B ) -> A < C ) $=
    ( cr wcel wa clt wbr cle simpl id syl simpr lelttrd ) ADEZBDEZFZCDEZFZBCGHZFZABIHZFZABCUCUAOUAUBJZUASOSTJZSQOQRJZQOOOPJOKLLLLUCUAPUDUASPUESQPUFOPMLLLUCUARUDUASRUEQRMLLUAUBMUCUATUDSTMLN $.
$}
