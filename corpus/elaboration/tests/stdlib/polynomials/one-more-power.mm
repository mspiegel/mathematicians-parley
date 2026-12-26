$( tests/stdlib/polynomials/one-more-power, elaborated from tests/stdlib/polynomials.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/polynomials/descending-powers-step.mm $]

${
  $d A j $.
  $d B j $.
  tests.stdlib.polynomials.one-more-power $p |- ( ( A : NN0 --> RR /\ B e. RR ) -> sum_ j e. ( 0 ... ( 3 + 1 ) ) ( ( A ` j ) x. ( B ^ ( ( 3 + 1 ) - j ) ) ) = ( ( B x. sum_ j e. ( 0 ... 3 ) ( ( A ` j ) x. ( B ^ ( 3 - j ) ) ) ) + ( A ` ( 3 + 1 ) ) ) ) $=
    ( cn0 cr wf wcel wa c3 cc0 c1 caddc co cfz cv cfv cmin cexp cmul csu wceq 3nn0 a1i simpl id syl jca simpr stdlib.polynomials.descending-powers-step ) DEAFZBEGZHZIDGZUJHZUKHJIKLMZNMCOZAPZBUOUPQMRMSMCTBJINMUQBIUPQMRMSMCTSMUOAPLMUAULUNUKULUMUJUMULUBUCULUJUJUJUKUDUJUEUFUGUJUKUHUGIABCUIUF $.
$}
