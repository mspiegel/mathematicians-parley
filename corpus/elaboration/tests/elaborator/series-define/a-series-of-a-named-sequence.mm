$( tests/elaborator/series-define/a-series-of-a-named-sequence, elaborated from tests/elaborator/series-define.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/sequences/series-value.mm $]

${
  $d f g h i j k l m n o p q r s $.
  $d A f g h i j k l m n o p q r s $.
  $d B f g h i j k l m n o p q r s $.
  tests.elaborator.series-define.a-series-of-a-named-sequence $p |- ( ( ( A : NN --> RR /\ B e. RR ) /\ A. k e. RR ( 0 < k -> E. m e. NN A. n e. NN ( m <_ n -> ( abs ` ( ( ( q e. NN |-> sum_ r e. ( 1 ... q ) ( A ` r ) ) ` n ) - B ) ) < k ) ) ) -> ( iota_ j e. RR A. k e. RR ( 0 < k -> E. m e. NN A. n e. NN ( m <_ n -> ( abs ` ( ( ( p e. NN |-> sum_ i e. ( 1 ... p ) ( A ` i ) ) ` n ) - j ) ) < k ) ) ) = B ) $=
    ( cn cr wf wcel wa cc0 cv clt wbr cle c1 cfz co cfv csu cmpt cmin cabs wi wral wrex vl vs vo cdiv wceq wex crio cvv nnex a1i mptexg syl elisset vf vg cn0 vh nn0ex simpl id simpr jca stdlib.sequences.series-value ex exlimdv mpd ) KLAMZBLNZOZPEQZRSZFQZGQZTSZWDIKUAIQZUBUCZHQZAUDZHUEZUFZUDZBUGUCZUHUDZWARSZUIZGKUJZFKUKZUIZELUJZOZULQZUMKUAUMQZUBUCZUAUNQZUOUCZUNUEZUFZUPZULUQZWBWEWDJKUAJQZUBUCZCQZAUDZCUEZUFZUDZDQZUGUCZUHUDZWARSZUIZGKUJZFKUKZUIZELUJZDLURZBUPZXAXHUSNZXJXAKUSNZYIYJXAUTVAUMKXGUSVBVCULXHUSVDVCXAXIYHULXAXIYHXAXIOZVEQZVFVGUAVFQZUBUCZUAVHQZUOUCZVHUEZUFZUPZVEUQZYHYKYRUSNZYTYKVGUSNZUUAUUBYKVIVAVFVGYQUSVBVCVEYRUSVDVCYKYSYHVEYKYSYHYKYSOZXAYHUUCVTWTUUCVRVSUUCYKVRYKYSVJZYKXAVRXAXIVJZXAVTVRVTWTVJZVTVRVRVRVSVJVRVKVCVCVCVCUUCYKVSUUDYKXAVSUUEXAVTVSUUFVRVSVLVCVCVCVMUUCYKWTUUDYKXAWTUUEVTWTVLVCVCVMABCDEFGHIJVNVCVOVPVQVOVPVQ $.
$}
