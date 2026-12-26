$( tests/elaborator/a-one-to-one-value-carried/a-one-to-one-value-carried, elaborated from tests/elaborator/a-one-to-one-value-carried.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.elaborator.a-one-to-one-value-carried.a-one-to-one-value-carried $p |- ( ( ( A e. NN /\ ( B : ( 1 ... A ) --> QQ /\ B : ( 1 ... A ) -1-1-> QQ ) ) /\ C e. ( 1 ... A ) ) -> -u ( B ` C ) e. RR ) $=
    ( cn wcel c1 cfz co cq wf wf1 wa cfv cr simpl simpr syl f1f ffvelcdm syl2anc qre renegcld ) ADEZFAGHZIBJZUDIBKZLZLZCUDEZLZCBMZUJUKIEZUKNEUJUEUIULUJUFUEUJUGUFUJUHUGUHUIOUCUGPQUEUFPQUDIBRQUHUIPUDICBSTUKUAQUB $.
$}
