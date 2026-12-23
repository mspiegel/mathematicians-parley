$( tests/stdlib/matrices/a-real-sum-of-entries-swapped, elaborated from tests/stdlib/matrices.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/proved.mm $]

${
  $d i j $.
  $d A i j $.
  $d B i j $.
  $d C i j $.
  tests.stdlib.matrices.a-real-sum-of-entries-swapped $p |- ( ( ( A e. NN /\ B e. NN ) /\ C e. ( RR ^m ( ( 1 ... A ) X. ( 1 ... B ) ) ) ) -> sum_ i e. ( 1 ... A ) sum_ j e. ( 1 ... B ) ( i C j ) = sum_ j e. ( 1 ... B ) sum_ i e. ( 1 ... A ) ( i C j ) ) $=
    ( cn wcel wa cr c1 cfz co cxp cmap cfn fzfi a1i cc wss gmrcmapss simpr sseldd gmcsumcom ) AFGZBFGZHZCIJAKLZJBKLZMZNLZGZHZDEUGUHCUGOGULJAPQUHOGULJBPQULUJRUINLZCUJUMSULUITQUFUKUAUBUC $.
$}
