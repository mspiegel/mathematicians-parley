$( tests/elaborator/sum-letter-at-a-symbol-recursion/the-powers-map-by-its-definition, elaborated from tests/elaborator/sum-letter-at-a-symbol-recursion.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  $d j k m p q x $.
  $d A j k m p q x $.
  $d B j k m p q x $.
  $d C j k m p q x $.
  tests.elaborator.sum-letter-at-a-symbol-recursion.the-powers-map-by-its-definition $p |- ( ( ( A : RR --> RR /\ B e. NN0 ) /\ C e. RR ) -> ( x e. RR |-> sum_ k e. ( 0 ... B ) ( ( A ` C ) x. ( x ^ k ) ) ) = ( m e. RR |-> sum_ j e. ( 0 ... B ) ( ( A ` C ) x. ( m ^ j ) ) ) ) $=
    ( cr wf cn0 wcel wa cc0 cfz co cfv cv cexp cmul csu cmpt wceq eqid a1i vq vp id oveq2d cbvsumv mpteq2ia simpl syl oveq1d sumeq2dv cbvmptv eqtri eqtr4i eqtrd ) HHBIZCJKZLZDHKZLZAHMCNOZDBPZAQZFQZROZSOZFTZUAZVKGHVDVEGQZEQZROZSOZETZUAZVKVKUBVCVKUCUDVKVQUBVCVKUEHVDVEUEQZUFQZROZSOZUFTZUAZVQVKAHVDVEVFVSROZSOZUFTZUAWCAHVJWFVJWFUBVFHKVDVIWEFUFVGVSUBZVHWDVESWGVGVSVFRWGUGUHUHUIUDUJAUEHWFWBVFVRUBZVDWEWAUFWHVSVDKZLZWDVTVESWJVFVRVSRWJWHWHWHWIUKWHUGULUMUHUNUOUPVQGHVDVEVLVSROZSOZUFTZUAWCGHVPWMVPWMUBVLHKVDVOWLEUFVMVSUBZVNWKVESWNVMVSVLRWNUGUHUHUIUDUJGUEHWMWBVLVRUBZVDWLWAUFWOWILZWKVTVESWPVLVRVSRWPWOWOWOWIUKWOUGULUMUHUNUOUPUQUDUR $.
$}
