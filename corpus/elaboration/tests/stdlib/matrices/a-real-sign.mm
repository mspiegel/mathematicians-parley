$( tests/stdlib/matrices/a-real-sign, elaborated from tests/stdlib/matrices.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/proved.mm $]

${
  tests.stdlib.matrices.a-real-sign $p |- ( ( A e. NN0 /\ B e. ( Base ` ( SymGrp ` ( 1 ... A ) ) ) ) -> ( ( pmSgn ` dom B ) ` B ) e. RR ) $=
    ( cn0 wcel c1 cfz co csymg cfv cbs wa simpr gsgnre ) ACDZBEAFGZHIZJIZDZKBANRLM $.
$}
