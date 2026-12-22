$( tests/stdlib/derivatives/open-but-for-a-point, elaborated from tests/stdlib/derivatives.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/proved.mm $]
$[ stdlib/derivatives/open-interval-open.mm $]
$[ stdlib/derivatives/open-without-point.mm $]

${
  $d m x $.
  $d A m x $.
  $d B m x $.
  $d C m x $.
  tests.stdlib.derivatives.open-but-for-a-point $p |- ( ( ( A e. RR /\ B e. RR ) /\ C e. ( A (,) B ) ) -> ( ( ( A (,) B ) \ { C } ) C_ RR /\ A. x e. ( ( A (,) B ) \ { C } ) E. m e. RR ( 0 < m /\ ( ( x - m ) (,) ( x + m ) ) C_ ( ( A (,) B ) \ { C } ) ) ) ) $=
    ( cr wcel wa cioo co cpw wss cc0 cv clt wbr cmin caddc wrex wral csn cdif cvv reex a1i ioossre jca gsspw syl simpl id simpr stdlib.derivatives.open-interval-open stdlib.derivatives.open-without-point ) BFGZCFGZHZDBCIJZGZHZURFKZGZURFLZMENZOPZANZVDQJZVFVDRJZIJZURLZHZEFSZAURTZHZHZUSHURDUAZUBZFLVEVIVQLHEFSAVQTHUTVOUSUTVBVNUTFUCGZVCHVBUTVRVCVRUTUDUEVCUTBCUFUEUGURFUCUHUIUTUQVNUTUOUPUTUQUOUQUSUJZUQUOUOUOUPUJUOUKUIUIUTUQUPVSUOUPULUIUGABCEUMUIUGUQUSULUGAURDEUNUI $.
$}
