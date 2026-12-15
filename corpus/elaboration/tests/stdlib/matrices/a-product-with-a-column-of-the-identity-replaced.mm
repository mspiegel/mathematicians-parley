$( tests/stdlib/matrices/a-product-with-a-column-of-the-identity-replaced, elaborated from tests/stdlib/matrices.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/proved.mm $]

${
  $d A u $.
  $d B u $.
  $d C u $.
  $d D u $.
  $d E u $.
  tests.stdlib.matrices.a-product-with-a-column-of-the-identity-replaced $p |- ( ( ( ( ( ( A e. NN /\ B e. ( RR ^m ( ( 1 ... A ) X. ( 1 ... A ) ) ) ) /\ C e. ( RR ^m ( ( 1 ... A ) X. ( 1 ... 1 ) ) ) ) /\ D e. ( RR ^m ( ( 1 ... A ) X. ( 1 ... 1 ) ) ) ) /\ E e. ( 1 ... A ) ) /\ ( B ( CCfld maMul <. ( 1 ... A ) , ( 1 ... A ) , ( 1 ... 1 ) >. ) C ) = D ) -> ( B ( CCfld maMul <. ( 1 ... A ) , ( 1 ... A ) , ( 1 ... A ) >. ) ( ( ( 1r ` ( ( 1 ... A ) Mat RRfld ) ) ( ( 1 ... A ) matRepV CCfld ) ( u e. ( 1 ... A ) |-> ( u C 1 ) ) ) ` E ) ) = ( ( B ( ( 1 ... A ) matRepV CCfld ) ( u e. ( 1 ... A ) |-> ( u D 1 ) ) ) ` E ) ) $=
    ( cn wcel cr c1 cfz co cxp cmap wa ccnfld cotp cmmul wceq crefld cmat cur cfv cv cmpt cmatrepV simpr wi simpl syl cc wss gmrcmapss a1i sseldd id gccramer2 mpd ) BGHZCIJBKLZUTMZNLZHZOZDIUTJJKLZMZNLZHZOZEVGHZOZFUTHZOZCDPUTUTVEQZRLZLZESZOZVQCFUTTUALZUBUCZAUTAUDZJDLZUEZUTPUFLZLZUCZPUTUTUTQZRLZLZFCAUTWAJELZUEZWDLZUCZSZVMVQUGVRVLVQWNUHZVRVMVLVMVQUIZVKVLUGUJVREUKVFNLZHZVLWOUHZVRVGWQEVGWQULZVRVFUMZUNZVRVMVJWPVMVKVJVKVLUIZVIVJUGUJUJUOVRDWQHZWRWSUHZVRVGWQDXBVRVMVHWPVMVKVHXCVKVIVHVIVJUIZVDVHUGUJUJUJUOVRCUKVANLZHZXDXEUHZVRVBXGCVBXGULVRVAUMUNVRVMVCWPVMVKVCXCVKVIVCXFVIVDVCVDVHUIZUSVCUGUJUJUJUJUOVRUSXHXIUHVRVMUSWPVMVKUSXCVKVIUSXFVIVDUSXJVDUSUSUSVCUIUSUPUJUJUJUJUJACFBEDUQUJURURURURUR $.
$}
