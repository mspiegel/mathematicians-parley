$( tests/stdlib/matrices/a-product-with-a-column-of-the-identity-replaced, elaborated from tests/stdlib/matrices.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/proved.mm $]

${
  tests.stdlib.matrices.a-product-with-a-column-of-the-identity-replaced $p |- ( ( ( ( ( ( A e. NN /\ B e. ( RR ^m ( ( 1 ... A ) X. ( 1 ... A ) ) ) ) /\ C e. ( RR ^m ( 1 ... A ) ) ) /\ D e. ( RR ^m ( 1 ... A ) ) ) /\ E e. ( 1 ... A ) ) /\ ( B ( RRfld maVecMul <. ( 1 ... A ) , ( 1 ... A ) >. ) C ) = D ) -> ( B ( RRfld maMul <. ( 1 ... A ) , ( 1 ... A ) , ( 1 ... A ) >. ) ( ( ( 1r ` ( ( 1 ... A ) Mat RRfld ) ) ( ( 1 ... A ) matRepV RRfld ) C ) ` E ) ) = ( ( B ( ( 1 ... A ) matRepV RRfld ) D ) ` E ) ) $=
    ( cn wcel cr c1 cfz co cxp cmap wa crefld cop cmvmul wceq cmat cur cfv cmatrepV cotp cmmul simpr wi simpl syl id gcramer2 mpd ) AFGZBHIAJKZUMLZMKZGZNZCHUMMKZGZNZDURGZNZEUMGZNZBCOUMUMPZQKZKZDRZNZVHBEUMOSKZTUAZCUMOUBKZKZUAZOUMUMUMUCZUDKZKZEBDVLKZUAZRZVDVHUEVIVCVHVTUFZVIVDVCVDVHUGZVBVCUEUHVIVAVCWAUFZVIVDVAWBVDVBVAVBVCUGZUTVAUEUHUHVIUSVAWCUFZVIVDUSWBVDVBUSWDVBUTUSUTVAUGZUQUSUEUHUHUHVIUPUSWEUFZVIVDUPWBVDVBUPWDVBUTUPWFUTUQUPUQUSUGZULUPUEUHUHUHUHVIULUPWGUFVIVDULWBVDVBULWDVBUTULWFUTUQULWHUQULULULUPUGULUIUHUHUHUHUHBEADCUJUHUKUKUKUKUK $.
$}
