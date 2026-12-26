$( tests/stdlib/sequences/a-convergent-bounded-on-both-sides, elaborated from tests/stdlib/sequences.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/sequences/convergent-abs-bounded.mm $]

${
  $d j k m n p $.
  $d A j k m n p $.
  $d B j k m n p $.
  tests.stdlib.sequences.a-convergent-bounded-on-both-sides $p |- ( ( ( A : NN --> RR /\ B e. RR ) /\ A. k e. RR ( 0 < k -> E. m e. NN A. n e. NN ( m <_ n -> ( abs ` ( ( A ` n ) - B ) ) < k ) ) ) -> E. j e. RR A. p e. NN ( abs ` ( A ` p ) ) <_ j ) $=
    ( cn cr wf wcel wa cc0 cv clt wbr cle cfv cmin co cabs wi wral wrex simpl id syl simpr jca stdlib.sequences.convergent-abs-bounded ) HIAJZBIKZLZMDNZOPZENZFNZQPZUQARZBSTZUARZUNOPZUBZFHUCZEHUDZUBZDIUCZLZVHGNARUARCNQPGHUCCIUDVHUMVGVHUKULVHUMUKUMVGUEZUMUKUKUKULUEUKUFUGUGVHUMULVIUKULUHUGUIUMVGUHUIABCDEFGUJUG $.
$}
