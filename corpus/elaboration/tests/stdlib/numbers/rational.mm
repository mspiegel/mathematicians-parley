$( tests/stdlib/numbers/rational, elaborated from tests/stdlib/numbers.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  $d k m p q x y $.
  $d A k m p q x y $.
  tests.stdlib.numbers.rational $p |- ( ( A e. RR /\ A e. QQ ) -> E. p e. ZZ E. q e. NN A = ( p / q ) ) $=
    ( cr wcel cq wa vx cv vy cdiv co wceq cn wrex cz simpr wb elq a1i mpbid vk vm id oveq2d eqeq2d cbvrexvw rexbii simpl syl oveq1d rexbidva bitri bitr4i ) ADEZAFEZGZAHIZJIZKLZMZJNOZHPOZACIZBIZKLZMZBNOZCPOZUQUPVCUOUPQUPVCRUQHJASTUAVCVIRUQVCAUBIZUCIZKLZMZUCNOZUBPOZVIVCAURVKKLZMZUCNOZHPOVOVBVRHPVAVQJUCNUSVKMZUTVPAVSUSVKURKVSUDUEUFUGUHVRVNHUBPURVJMZVQVMUCNVTVKNEZGZVPVLAWBURVJVKKWBVTVTVTWAUIVTUDUJUKUFULUGUMVIAVDVKKLZMZUCNOZCPOVOVHWECPVGWDBUCNVEVKMZVFWCAWFVEVKVDKWFUDUEUFUGUHWEVNCUBPVDVJMZWDVMUCNWGWAGZWCVLAWHVDVJVKKWHWGWGWGWAUIWGUDUJUKUFULUGUMUNTUA $.
$}
