$( tests/stdlib/calculus/inside-an-open-interval, elaborated from tests/stdlib/calculus.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/proved.mm $]

${
  tests.stdlib.calculus.inside-an-open-interval $p |- ( ( ( A e. RR /\ B e. RR ) /\ C e. ( A (,) B ) ) -> ( ( C e. RR /\ A < C ) /\ C < B ) ) $=
    ( cr wcel wa cioo co clt wbr w3a simpr simpl id syl gelioo2 mpbid simp1d simp2d jca simp3d ) ADEZBDEZFZCABGHZEZFZCDEZACIJZFCBIJZUGUHUIUGUHUIUJUGUFUHUIUJKZUDUFLZUGABCUGUDUBUDUFMZUDUBUBUBUCMZUBNZOZOZUGUDUCUMUBUCLZOZPZQZRUGUHUIUJVASTUGUHUIUJVAUAT $.
$}
