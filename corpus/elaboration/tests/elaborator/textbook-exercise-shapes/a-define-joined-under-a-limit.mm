$( tests/elaborator/textbook-exercise-shapes/a-define-joined-under-a-limit, elaborated from tests/elaborator/textbook-exercise-shapes.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  $d j k m n p q r s $.
  $d A j k m n p q r s $.
  $d B j k m n p q r s $.
  tests.elaborator.textbook-exercise-shapes.a-define-joined-under-a-limit $p |- ( ( ( A : NN --> RR /\ B e. RR ) /\ A. k e. RR ( 0 < k -> E. m e. NN A. n e. NN ( m <_ n -> ( abs ` ( ( ( j e. NN |-> sum_ p e. ( 1 ... j ) ( A ` p ) ) ` n ) - B ) ) < k ) ) ) -> A. k e. RR ( 0 < k -> E. m e. NN A. n e. NN ( m <_ n -> ( abs ` ( ( ( j e. NN |-> sum_ p e. ( 1 ... j ) ( A ` p ) ) ` n ) - B ) ) < k ) ) ) $=
    ( cn cr wf wcel wa cc0 cv clt wbr cle c1 cfz co cfv csu cmpt cmin cabs wi wral wrex vs vq vr wceq wex cvv nnex a1i mptexg syl elisset simpl simpr ex exlimdv mpd ) HIAJZBIKZLZMDNZOPZENZFNZQPZVKCHRCNZSTZGNZAUAZGUBZUCZUAZBUDTZUEUAZVHOPZUFZFHUGZEHUHZUFZDIUGZLZUINZUJHRUJNZSTZUKNZAUAZUKUBZUCZULZUIUMZWGWHWOUNKZWQWHHUNKZWRWSWHUOUPUJHWNUNUQURUIWOUNUSURWHWPWGUIWHWPWGWHWPLWHWGWHWPUTVGWGVAURVBVCVD $.
$}
