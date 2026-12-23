$( tests/stdlib/calculus/a-convergent-bounded-on-both-sides, elaborated from tests/stdlib/calculus.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/calculus/convergent-abs-bounded.mm $]

${
  $d k m n $.
  $d A k m n $.
  $d B k m n $.
  tests.stdlib.calculus.a-convergent-bounded-on-both-sides $p |- ( ( ( A : NN --> RR /\ B e. RR ) /\ ( n e. NN |-> ( A ` n ) ) ~~> B ) -> E. k e. RR A. m e. NN ( abs ` ( A ` m ) ) <_ k ) $=
    ( cn cr wf wcel wa cv cfv cmpt cli wbr cabs cle wral wrex simpl id syl simpr jca stdlib.calculus.convergent-abs-bounded ) FGAHZBGIZJZEFEKZALZMZBNOZJZUMDKALPLCKQODFRCGSUMUHULUMUFUGUMUHUFUHULTZUHUFUFUFUGTUFUAUBUBUMUHUGUNUFUGUCUBUDUHULUCUDABCDEUEUB $.
$}
