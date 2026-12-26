$( tests/elaborator/a-cited-letter-bound-in-its-own-hypothesis/positive-at-a-point, elaborated from tests/elaborator/a-cited-letter-bound-in-its-own-hypothesis.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  $d A n $.
  $d B n $.
  tests.elaborator.a-cited-letter-bound-in-its-own-hypothesis.positive-at-a-point $p |- ( ( ( A e. NN /\ B : NN --> RR ) /\ A. n e. NN 0 < ( B ` n ) ) -> 0 < ( B ` A ) ) $=
    ( cn wcel cr wf wa cc0 cv cfv clt wbr wral simpr wi simpl id syl wceq fveq2d breq2d rspcv mpd ) ADEZDFBGZHZICJZBKZLMZCDNZHZUKIABKZLMZUGUKOULUEUKUNPULUGUEUGUKQUGUEUEUEUFQUERSSUJUNCADUHATZUIUMILUOUHABUORUAUBUCSUD $.
$}
