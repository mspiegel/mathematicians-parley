$( tests/elaborator/transitivity/a-chain-through-a-turned-order, elaborated from tests/elaborator/transitivity.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.elaborator.transitivity.a-chain-through-a-turned-order $p |- ( ( ( ( ( A e. RR /\ B e. RR ) /\ C e. RR ) /\ A <_ B ) /\ B < C ) -> A < C ) $=
    ( cr wcel wa cle wbr clt simpl id syl simpr lelttrd ) ADEZBDEZFZCDEZFZABGHZFZBCIHZFZABCUCUAOUAUBJZUASOSTJZSQOQRJZQOOOPJOKLLLLUCUAPUDUASPUESQPUFOPMLLLUCUARUDUASRUEQRMLLUCUATUDSTMLUAUBMN $.
$}
