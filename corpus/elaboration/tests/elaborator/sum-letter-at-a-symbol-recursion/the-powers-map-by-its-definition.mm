$( tests/elaborator/sum-letter-at-a-symbol-recursion/the-powers-map-by-its-definition, elaborated from tests/elaborator/sum-letter-at-a-symbol-recursion.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/definitions.mm $]

${
  $d j k m p q x $.
  $d A j k m p q x $.
  $d B j k m p q x $.
  $d C j k m p q x $.
  tests.elaborator.sum-letter-at-a-symbol-recursion.the-powers-map-by-its-definition $p |- ( ( ( A : RR --> RR /\ B e. NN0 ) /\ C e. RR ) -> ( x e. RR |-> sum_ k e. ( 0 ... B ) ( ( A ` C ) x. ( x ^ k ) ) ) = ( m e. RR |-> sum_ j e. ( 0 ... B ) ( ( A ` C ) x. ( m ^ j ) ) ) ) $=
    ( cr wf cn0 wcel wa cc0 cfz co cfv cv cexp cmul csu cmpt wceq eqid a1i vq vp id oveq2d cbvsumv mpteq2ia simpl syl oveq1d sumeq2dv cbvmptv eqtri eqtr4i eqtrd ) HHBIZCJKZLZDHKZLZAHMCNOZDBPZAQZFQZROZSOZFTZUAZVKGHVDVEGQZEQZROZSOZETZUAZVKVKUBVCVKUCUDVKVQUBVCVKUEHVDVEUEQZUFQZROZSOZUFTZUAZVQVKAHVDVEVFVSROZSOZUFTZUAWCAHVJWFVJWFUBVFHKVDVIWEFUFVGVSUBZVHWDVESWGVGVSVFRWGUGUHUHUIUDUJAUEHWFWBVFVRUBZVDWEWAUFWHVSVDKZLZWDVTVESWJVFVRVSRWJWHWHWHWIUKWHUGULUMUHUNUOUPVQGHVDVEVLVSROZSOZUFTZUAWCGHVPWMVPWMUBVLHKVDVOWLEUFVMVSUBZVNWKVESWNVMVSVLRWNUGUHUHUIUDUJGUEHWMWBVLVRUBZVDWLWAUFWOWILZWKVTVESWPVLVRVSRWPWOWOWOWIUKWOUGULUMUHUNUOUPUQUDUR $.
$}
