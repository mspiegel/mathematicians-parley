$( tests/stdlib/calculus/a-limit-above-a-late-bound, elaborated from tests/stdlib/calculus.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/calculus/limit-at-least.mm $]

${
  $d A n $.
  $d B n $.
  $d C n $.
  $d D n $.
  tests.stdlib.calculus.a-limit-above-a-late-bound $p |- ( ( ( ( ( ( A : NN --> RR /\ B e. RR ) /\ ( n e. NN |-> ( A ` n ) ) ~~> B ) /\ C e. RR ) /\ D e. NN ) /\ A. n e. NN ( D <_ n -> C <_ ( A ` n ) ) ) -> C <_ B ) $=
    ( cn cr wf wcel wa cv cfv cmpt cli wbr cle wi wral simpl id syl simpr jca stdlib.calculus.limit-at-least ) FGAHZBGIZJZEFEKZALZMZBNOZJZCGIZJZDFIZJZDUHPOZCUIPOZQZEFRZJZVACBPOVAUPUTVAUNUOVAULUMVAUGUKVAUEUFVAUPUEUPUTSZUPUNUEUNUOSZUNULUEULUMSZULUGUEUGUKSZUGUEUEUEUFSUETUAUAUAUAUAVAUPUFVBUPUNUFVCUNULUFVDULUGUFVEUEUFUBUAUAUAUAUCVAUPUKVBUPUNUKVCUNULUKVDUGUKUBUAUAUAUCVAUPUMVBUPUNUMVCULUMUBUAUAUCVAUPUOVBUNUOUBUAUCUPUTUBUCABCDEUDUA $.
$}
