$( tests/stdlib/matrices/a-real-matrix-sum-left-product, elaborated from tests/stdlib/matrices.proof by parley build.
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
  tests.stdlib.matrices.a-real-matrix-sum-left-product $p |- ( ( ( ( ( A e. NN /\ B e. ZZ ) /\ C e. ZZ ) /\ D e. ( RR ^m ( ( 1 ... A ) X. ( 1 ... A ) ) ) ) /\ E : ( B ... C ) --> ( RR ^m ( ( 1 ... A ) X. ( 1 ... A ) ) ) ) -> ( D ( CCfld maMul <. ( 1 ... A ) , ( 1 ... A ) , ( 1 ... A ) >. ) ( ( ( 1 ... A ) Mat CCfld ) gsum ( k e. ( B ... C ) |-> ( E ` k ) ) ) ) = ( ( ( 1 ... A ) Mat CCfld ) gsum ( k e. ( B ... C ) |-> ( D ( CCfld maMul <. ( 1 ... A ) , ( 1 ... A ) , ( 1 ... A ) >. ) ( E ` k ) ) ) ) ) $=
    ( cn wcel cz wa cr c1 cfz co cxp cmap wf cv cfv cfn fzfi a1i cc wss gmrcmapss simpl simpr syl sseldd fssd ffvelcdmda gmcsumlmul ) AGHZBIHZJZCIHZJZDKLAMNZUROZPNZHZJZBCMNZUTFQZJZVCDERZFSEURURTHVELAUAUBVCTHVEBCUAUBVEUTUCUSPNZDUTVGUDZVEUSUEZUBZVEVBVAVBVDUFUQVAUGUHUIVEVCVGVFFVEVCUTVGFVBVDUGVJUJUKUL $.
$}
