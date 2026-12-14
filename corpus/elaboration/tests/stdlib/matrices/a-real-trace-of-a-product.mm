$( tests/stdlib/matrices/a-real-trace-of-a-product, elaborated from tests/stdlib/matrices.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/proved.mm $]
$[ stdlib/matrices/trace-of-a-product.mm $]

${
  $d A u $.
  $d B u $.
  $d C u $.
  $d D u $.
  tests.stdlib.matrices.a-real-trace-of-a-product $p |- ( ( ( ( A e. NN /\ B e. NN ) /\ C e. ( RR ^m ( ( 1 ... A ) X. ( 1 ... B ) ) ) ) /\ D e. ( RR ^m ( ( 1 ... B ) X. ( 1 ... A ) ) ) ) -> sum_ u e. ( 1 ... A ) ( u ( C ( CCfld maMul <. ( 1 ... A ) , ( 1 ... B ) , ( 1 ... A ) >. ) D ) u ) = sum_ u e. ( 1 ... B ) ( u ( D ( CCfld maMul <. ( 1 ... B ) , ( 1 ... A ) , ( 1 ... B ) >. ) C ) u ) ) $=
    ( cn wcel wa cr c1 cfz co cxp cmap cc cv ccnfld cotp cmmul csu wceq simpl id syl simpr jca simpld simprd gmcress stdlib.matrices.trace-of-a-product ) BFGZCFGZHZDIJBKLZJCKLZMZNLZGZHZEIUOUNMZNLZGZHZUMDOUPNLZGZHZEOUTNLZGZHUNAPZVIDEQUNUOUNRSLLLATUOVIVIEDQUOUNUORSLLLATUAVCVFVHVCUMVEVCUKULVCUSUKUSVBUBZUSUMUKUMURUBZUMUKUKUKULUBUKUCUDUDUDVCUSULVJUSUMULVKUKULUEUDUDUFVCUPDVCUMURVCUSVBVCUCZUGUHUIUFVCUTEVCUSVBVLUHUIUFABCDEUJUD $.
$}
