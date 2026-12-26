$( tests/elaborator/series-define/a-named-series-over-a-renamed-letter, elaborated from tests/elaborator/series-define.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  $d f g h i j k l m n o p s $.
  $d A f g h i j k l m n o p s $.
  tests.elaborator.series-define.a-named-series-over-a-renamed-letter $p |- ( ( A : NN --> RR /\ ( iota_ j e. RR A. k e. RR ( 0 < k -> E. m e. NN A. n e. NN ( m <_ n -> ( abs ` ( ( ( p e. NN |-> sum_ i e. ( 1 ... p ) ( A ` i ) ) ` n ) - j ) ) < k ) ) ) = 2 ) -> ( iota_ j e. RR A. k e. RR ( 0 < k -> E. m e. NN A. n e. NN ( m <_ n -> ( abs ` ( ( ( p e. NN |-> sum_ i e. ( 1 ... p ) ( A ` i ) ) ` n ) - j ) ) < k ) ) ) = 2 ) $=
    ( cn cr wf cc0 cv clt wbr cle c1 cfz co cfv csu cmpt cmin cabs wi wral wrex crio c2 wceq wa vl vs vo cdiv wex cvv wcel nnex a1i mptexg syl elisset vf vg cn0 vh nn0ex simpl simpr ex exlimdv mpd ) HIAJZKDLZMNZELZFLZONZVQGHPGLZQRZBLZASZBTZUAZSZCLZUBRZUCSZVNMNZUDZFHUEZEHUFZUDZDIUEZCIUGZUHUIZUJZUKLZULHPULLZQRZPUMLZUNRZUMTZUAZUIZUKUOZWPWQXDUPUQZXFWQHUPUQZXGXHWQURUSULHXCUPUTVAUKXDUPVBVAWQXEWPUKWQXEWPWQXEUJZVCLZVDVEPVDLZQRZPVFLZUNRZVFTZUAZUIZVCUOZWPXIXPUPUQZXRXIVEUPUQZXSXTXIVGUSVDVEXOUPUTVAVCXPUPVBVAXIXQWPVCXIXQWPXIXQUJXIWPXIXQVHXIWQWPWQXEVHVMWPVIVAVAVJVKVLVJVKVL $.
$}
