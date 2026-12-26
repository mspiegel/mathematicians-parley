$( tests/stdlib/limits/a-function-bounded-near-its-limit, elaborated from tests/stdlib/limits.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/proved.mm $]
$[ stdlib/limits/limit-bounded-near.mm $]

${
  $d j k m p x $.
  $d A j k m p x $.
  $d B j k m p x $.
  $d C j k m p x $.
  tests.stdlib.limits.a-function-bounded-near-its-limit $p |- ( ( ( ( A : RR --> RR /\ B e. RR ) /\ C e. RR ) /\ A. k e. RR ( 0 < k -> E. m e. RR ( ( 0 < m /\ ( ( ( B - m ) (,) ( B + m ) ) \ { B } ) C_ dom A ) /\ A. x e. RR ( ( 0 < ( abs ` ( x - B ) ) /\ ( abs ` ( x - B ) ) < m ) -> ( abs ` ( ( A ` x ) - C ) ) < k ) ) ) ) -> E. j e. RR ( 0 < j /\ A. p e. RR ( ( 0 < ( abs ` ( p - B ) ) /\ ( abs ` ( p - B ) ) < j ) -> ( abs ` ( A ` p ) ) < ( ( abs ` C ) + 1 ) ) ) ) $=
    ( cr wf wcel wa cc0 cv clt wbr cmin co caddc cioo csn cdif cdm wss cabs cfv wi wral wrex cpw c1 cvv reex a1i ssid jca gsspw syl simpl id simpr stdlib.limits.limit-bounded-near ) IIBJZCIKZLZDIKZLZMFNZOPZMGNZOPZCVJQRZCVJSRZTRZCUAZUBZBUCZUDZLZMANZCQRZUEUFZOPZWBVJOPZLZVTBUFZDQRZUEUFZVHOPZUGZAIUHZLZGIUIZUGZFIUHZLZIIUJZKZVCLZVDLZVFLZWOLMENZOPMHNZCQRZUEUFZOPXEXBOPLXCBUFUEUFDUEUFUKSROPUGHIUHLEIUIWPXAWOWPWTVFWPWSVDWPWRVCWPIULKZIIUDZLWRWPXFXGXFWPUMUNXGWPIUOUNUPIIULUQURWPVGVCVGWOUSZVGVEVCVEVFUSZVEVCVCVCVDUSVCUTURURURUPWPVGVDXHVGVEVDXIVCVDVAURURUPWPVGVFXHVEVFVAURUPVGWOVAUPAIBCDEFGHVBUR $.
$}
