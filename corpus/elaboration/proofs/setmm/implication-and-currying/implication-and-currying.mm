$( proofs/setmm/implication-and-currying/implication-and-currying, elaborated from proofs/setmm/implication-and-currying.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  proofs.setmm.implication-and-currying.implication-and-currying $p |- ( ( ( A e. RR /\ B e. RR ) /\ C e. RR ) -> ( ( ( A = 0 /\ B = 0 ) -> C = 0 ) <-> ( A = 0 -> ( B = 0 -> C = 0 ) ) ) ) $=
    ( cr wcel wa cc0 wceq wi simpl simpr syl jca mpd ex impbida ) ADEZBDEZFZCDEZFZAGHZBGHZFZCGHZIZUBUCUEIZIZUAUFFZUBUGUIUBFZUCUEUJUCFZUDUEUKUBUCUKUJUBUJUCJZUIUBKLUJUCKMUKUJUFULUJUIUFUIUBJUAUFKLLNOOUAUHFZUDUEUMUDFZUCUEUNUDUCUMUDKZUBUCKLUNUBUGUNUDUBUOUBUCJLUNUMUHUMUDJUAUHKLNNOP $.
$}
