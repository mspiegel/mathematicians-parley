$( tests/stdlib/matrices/a-real-matrix-sum-left-product, elaborated from tests/stdlib/matrices.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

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
