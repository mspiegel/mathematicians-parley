$( tests/elaborator/a-phrase-of-two-parts-as-one-condition/beside-another-condition, elaborated from tests/elaborator/a-phrase-of-two-parts-as-one-condition.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  $d A s $.
  $d B s $.
  tests.elaborator.a-phrase-of-two-parts-as-one-condition.beside-another-condition $p |- ( ( ( ( ( A e. RR /\ A. s e. RR ( ( ( 0 <_ s /\ s <_ A ) /\ -. s = 1 ) -> ( s x. s ) < 3 ) ) /\ B e. RR ) /\ ( 0 <_ B /\ B <_ A ) ) /\ -. B = 1 ) -> ( B x. B ) < 3 ) $=
    ( cr wcel cc0 cv cle wbr wa c1 wceq wn cmul co c3 clt wi wral simpl simpr syl jca id breq2d breq1d anbi12d eqeq1d notbid oveq12d imbi12d rspcv mpd ) ADEZFCGZHIZUOAHIZJZUOKLZMZJZUOUONOZPQIZRZCDSZJZBDEZJZFBHIZBAHIZJZJZBKLZMZJZVKVNJZBBNOZPQIZVOVKVNVOVLVKVLVNTZVHVKUAUBVLVNUAUCVOVEVPVRRZVOVLVEVSVLVHVEVHVKTZVHVFVEVFVGTUNVEUAUBUBUBVOVGVEVTRVOVLVGVSVLVHVGWAVFVGUAUBUBVDVTCBDUOBLZVAVPVCVRWBURVKUTVNWBUPVIUQVJWBUOBFHWBUDZUEWBUOBAHWCUFUGWBUSVMWBUOBKWCUHUIUGWBVBVQPQWBUOBUOBNWCWCUJUFUKULUBUMUM $.
$}
