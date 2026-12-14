$( tests/elaborator/a-one-to-one-value-carried/a-one-to-one-value-carried, elaborated from tests/elaborator/a-one-to-one-value-carried.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/definitions.mm $]

${
  tests.elaborator.a-one-to-one-value-carried.a-one-to-one-value-carried $p |- ( ( ( A e. NN /\ ( B : ( 1 ... A ) --> QQ /\ B : ( 1 ... A ) -1-1-> QQ ) ) /\ C e. ( 1 ... A ) ) -> -u ( B ` C ) e. RR ) $=
    ( cn wcel c1 cfz co cq wf wf1 wa cfv cr simpl simpr syl f1f ffvelcdm syl2anc qre renegcld ) ADEZFAGHZIBJZUDIBKZLZLZCUDEZLZCBMZUJUKIEZUKNEUJUEUIULUJUFUEUJUGUFUJUHUGUHUIOUCUGPQUEUFPQUDIBRQUHUIPUDICBSTUKUAQUB $.
$}
