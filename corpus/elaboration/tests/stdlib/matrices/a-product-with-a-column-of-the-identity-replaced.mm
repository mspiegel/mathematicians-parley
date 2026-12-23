$( tests/stdlib/matrices/a-product-with-a-column-of-the-identity-replaced, elaborated from tests/stdlib/matrices.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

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
