$( tests/stdlib/matrices/a-real-trace-of-a-product, elaborated from tests/stdlib/matrices.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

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
