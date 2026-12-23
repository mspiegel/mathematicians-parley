$( tests/stdlib/reasoning/iff-not-from-right, elaborated from tests/stdlib/reasoning.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.stdlib.reasoning.iff-not-from-right $p |- ( ( ( A e. RR /\ ( A = 0 <-> ( A ^ 2 ) = 0 ) ) /\ -. ( A ^ 2 ) = 0 ) -> -. A = 0 ) $=
    ( cr wcel cc0 wceq c2 cexp co wb wa wn wne simpr df-ne a1i bicomd mpbid simpl syl mtbird ) ABCZADEZAFGHZDEZIZJZUDKZJZUBUDUHUCDLZUGUHUGUIUFUGMUHUIUGUIUGIZUHUCDNZOZPQULQUHUFUEUFUGRUAUEMST $.
$}
