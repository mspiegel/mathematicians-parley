$( tests/stdlib/matrices/a-real-matrix-sum-of-multiples, elaborated from tests/stdlib/matrices.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/proved.mm $]

${
  $d A k $.
  $d B k $.
  $d C k $.
  $d D k $.
  $d E k $.
  tests.stdlib.matrices.a-real-matrix-sum-of-multiples $p |- ( ( ( ( ( A e. NN /\ B e. ZZ ) /\ C e. ZZ ) /\ D e. ( RR ^m ( ( 1 ... A ) X. ( 1 ... A ) ) ) ) /\ E : ( B ... C ) --> RR ) -> ( ( ( 1 ... A ) Mat CCfld ) gsum ( k e. ( B ... C ) |-> ( ( ( ( 1 ... A ) X. ( 1 ... A ) ) X. { ( E ` k ) } ) oF x. D ) ) ) = ( ( ( ( 1 ... A ) X. ( 1 ... A ) ) X. { sum_ k e. ( B ... C ) ( E ` k ) } ) oF x. D ) ) $=
    ( cn wcel cz wa cr c1 cfz co cxp cmap wf cv cfv cfn fzfi a1i cc wss gmrcmapss simpl simpr syl sseldd ax-resscn fssd ffvelcdmda gmcsummuls ) AGHZBIHZJZCIHZJZDKLAMNZUSOZPNZHZJZBCMNZKFQZJZVDERZFSDEUSUSTHVFLAUAUBVDTHVFBCUAUBVFVAUCUTPNZDVAVHUDVFUTUEUBVFVCVBVCVEUFURVBUGUHUIVFVDUCVGFVFVDKUCFVCVEUGKUCUDVFUJUBUKULUM $.
$}
