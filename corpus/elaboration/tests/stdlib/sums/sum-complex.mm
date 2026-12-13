$( tests/stdlib/sums/sum-complex, elaborated from tests/stdlib/sums.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/definitions.mm $]

${
  $d A k $.
  $d B k $.
  tests.stdlib.sums.sum-complex $p |- ( ( A e. NN /\ B : ( 1 ... A ) --> CC ) -> sum_ k e. ( 1 ... A ) ( B ` k ) e. CC ) $=
    ( cn wcel c1 cfz co cc wf wa cv cfv cfn fzfi a1i simpr ffvelcdmda fsumcl ) ADEZFAGHZIBJZKZUACLZBMCUANEUCFAOPUCUAIUDBTUBQRS $.
$}
