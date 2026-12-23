$( tests/stdlib/calculus/an-increasing-bounded-sequence-converges, elaborated from tests/stdlib/calculus.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/calculus/monotone-limit.mm $]

${
  $d j k m n p q $.
  $d A j k m n p q $.
  $d B j k m n p q $.
  tests.stdlib.calculus.an-increasing-bounded-sequence-converges $p |- ( ( ( ( A : NN --> RR /\ A. m e. NN ( A ` m ) <_ ( A ` ( m + 1 ) ) ) /\ B e. RR ) /\ A. m e. NN ( A ` m ) <_ B ) -> E. k e. RR ( n e. NN |-> ( A ` n ) ) ~~> k ) $=
    ( cn cr wf cv cfv c1 caddc co cle wbr wral wa wcel cmpt vj cli wrex simpl id syl simpr wb vp wceq fveq2d oveq1d breq12d cbvralvw bitr4i a1i mpbid jca breq1d stdlib.calculus.monotone-limit vq breq2d cbvrexvw ) FGAHZDIZAJZVDKLMZAJZNOZDFPZQZBGRZQZVEBNOZDFPZQZEFEIZAJZSZTIZUAOZTGUBZVRCIZUAOZCGUBZVOVCVQVPKLMZAJZNOZEFPZQZVKQZVQBNOZEFPZQWAVOWJWLVOWIVKVOVCWHVOVLVCVLVNUCZVLVJVCVJVKUCZVJVCVCVCVIUCVCUDUEUEUEVOVIWHVOVLVIWMVLVJVIWNVCVIUFUEUEVIWHUGVOVIUHIZAJZWOKLMZAJZNOZUHFPWHVHWSDUHFVDWOUIZVEWPVGWRNWTVDWOAWTUDZUJZWTVFWQAWTVDWOKLXAUKUJULUMWGWSEUHFVPWOUIZVQWPWFWRNXCVPWOAXCUDZUJZXCWEWQAXCVPWOKLXDUKUJULUMUNUOUPUQVOVLVKWMVJVKUFUEUQVOVNWLVLVNUFVNWLUGVOVNWPBNOZUHFPWLVMXFDUHFWTVEWPBNXBURUMWKXFEUHFXCVQWPBNXEURUMUNUOUPUQABTEUSUEWAWDUGVOWAVRUTIZUAOZUTGUBWDVTXHTUTGVSXGUIZVSXGVRUAXIUDVAVBWCXHCUTGWBXGUIZWBXGVRUAXJUDVAVBUNUOUP $.
$}
