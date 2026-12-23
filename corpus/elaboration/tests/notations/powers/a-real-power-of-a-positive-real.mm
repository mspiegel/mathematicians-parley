$( tests/notations/powers/a-real-power-of-a-positive-real, elaborated from tests/notations/powers.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/proved.mm $]

${
  tests.notations.powers.a-real-power-of-a-positive-real $p |- ( ( ( A e. RR /\ 0 < A ) /\ B e. RR ) -> 0 < ( A ^c B ) ) $=
    ( cr wcel cc0 clt wbr wa w3a ccxp co simpl id syl simpr 3jca gcxpgt0 ) ACDZEAFGZHZBCDZHZRSUAIEABJKFGUBRSUAUBTRTUALZTRRRSLRMNNUBTSUCRSONTUAOPABQN $.
$}
