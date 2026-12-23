$( tests/stdlib/calculus/integral-over-a-point, elaborated from tests/stdlib/calculus.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  $d m s t $.
  $d A m s t $.
  $d B m s t $.
  tests.stdlib.calculus.integral-over-a-point $p |- ( ( A e. RR /\ B : RR --> RR ) -> S_ [ A -> A ] ( B ` s ) _d s = 0 ) $=
    ( cr wcel wf wa vt cv cfv cdit cc0 wceq ditg0 a1i wb vm id fveq2d cbvditgv eqeq1i bitri mpbid ) ADEZDDBFZGZHAAHIZBJZKZLMZCAACIZBJZKZLMZUJUFHAUHNOUJUNPUFUJQAAQIZBJZKZLMUNUIUQLHQAAUHUPUGUOMZUGUOBURRSTUAUQUMLQCAAUPULUOUKMZUOUKBUSRSTUAUBOUC $.
$}
