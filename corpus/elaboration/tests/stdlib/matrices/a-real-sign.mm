$( tests/stdlib/matrices/a-real-sign, elaborated from tests/stdlib/matrices.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/proved.mm $]

${
  tests.stdlib.matrices.a-real-sign $p |- ( ( A e. NN0 /\ B e. ( Base ` ( SymGrp ` ( 1 ... A ) ) ) ) -> ( ( pmSgn ` dom B ) ` B ) e. RR ) $=
    ( cn0 wcel c1 cfz co csymg cfv cbs wa simpr gsgnre ) ACDZBEAFGZHIZJIZDZKBANRLM $.
$}
