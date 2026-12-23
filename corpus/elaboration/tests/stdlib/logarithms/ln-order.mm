$( tests/stdlib/logarithms/ln-order, elaborated from tests/stdlib/logarithms.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.stdlib.logarithms.ln-order $p |- ( ( ( ( A e. RR /\ B e. RR ) /\ 0 < A ) /\ 0 < B ) -> ( A < B <-> ( log ` A ) < ( log ` B ) ) ) $=
    ( cr wcel wa cc0 clt wbr crp clog cfv wb simpl id syl simpr jca elrp a1i mpbird logltb ) ACDZBCDZEZFAGHZEZFBGHZEZAIDZBIDZEABGHAJKBJKGHLUHUIUJUHUIUBUEEZUHUBUEUHUFUBUFUGMZUFUDUBUDUEMZUDUBUBUBUCMUBNOOOUHUFUEULUDUEPOQUIUKLUHARSTUHUJUCUGEZUHUCUGUHUFUCULUFUDUCUMUBUCPOOUFUGPQUJUNLUHBRSTQABUAO $.
$}
