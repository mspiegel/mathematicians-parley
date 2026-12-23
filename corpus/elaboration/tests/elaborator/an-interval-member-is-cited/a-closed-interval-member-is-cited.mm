$( tests/elaborator/an-interval-member-is-cited/a-closed-interval-member-is-cited, elaborated from tests/elaborator/an-interval-member-is-cited.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/proved.mm $]

${
  tests.elaborator.an-interval-member-is-cited.a-closed-interval-member-is-cited $p |- ( ( ( A e. RR /\ B e. RR ) /\ C e. ( A [,] B ) ) -> 0 <_ ( C ^ 2 ) ) $=
    ( cr wcel wa cicc co cc0 c2 cexp cle wbr simpl id syl simpr geliccre syl3anc sqge0 ) ADEZBDEZFZCABGHZEZFZCDEZICJKHLMUFUAUBUEUGUFUCUAUCUENZUCUAUAUAUBNUAOPPUFUCUBUHUAUBQPUCUEQABCRSCTP $.
$}
