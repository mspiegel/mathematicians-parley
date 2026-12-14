$( tests/stdlib/matrices/a-real-sum-of-entries-swapped, elaborated from tests/stdlib/matrices.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/proved.mm $]

${
  $d i j $.
  $d A i j $.
  $d B i j $.
  $d C i j $.
  tests.stdlib.matrices.a-real-sum-of-entries-swapped $p |- ( ( ( A e. NN /\ B e. NN ) /\ C e. ( RR ^m ( ( 1 ... A ) X. ( 1 ... B ) ) ) ) -> sum_ i e. ( 1 ... A ) sum_ j e. ( 1 ... B ) ( i C j ) = sum_ j e. ( 1 ... B ) sum_ i e. ( 1 ... A ) ( i C j ) ) $=
    ( cn wcel wa cr c1 cfz co cxp cmap cfn fzfi a1i cc wss gmrcmapss simpr sseldd gmcsumcom ) AFGZBFGZHZCIJAKLZJBKLZMZNLZGZHZDEUGUHCUGOGULJAPQUHOGULJBPQULUJRUINLZCUJUMSULUITQUFUKUAUBUC $.
$}
