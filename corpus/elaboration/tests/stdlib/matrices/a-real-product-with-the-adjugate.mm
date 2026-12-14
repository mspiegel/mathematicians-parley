$( tests/stdlib/matrices/a-real-product-with-the-adjugate, elaborated from tests/stdlib/matrices.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/proved.mm $]

${
  tests.stdlib.matrices.a-real-product-with-the-adjugate $p |- ( ( A e. NN /\ B e. ( RR ^m ( ( 1 ... A ) X. ( 1 ... A ) ) ) ) -> ( B ( CCfld maMul <. ( 1 ... A ) , ( 1 ... A ) , ( 1 ... A ) >. ) ( ( ( 1 ... A ) maAdju CCfld ) ` B ) ) = ( ( ( ( 1 ... A ) X. ( 1 ... A ) ) X. { ( ( ( 1 ... A ) maDet CCfld ) ` B ) } ) oF x. ( 1r ` ( ( 1 ... A ) Mat RRfld ) ) ) ) $=
    ( cn wcel cr c1 cfz co cxp cmap wa cc ccnfld cmadu cfv cotp cmmul cmdat csn crefld cmat cur cmul cof wceq wss gmrcmapss a1i simpr sseldd wi simpl id syl gmcmadurid mpd ) ACDZBEFAGHZURIZJHZDZKZBLUSJHZDZBBURMNHZOZMURURURPZQHZHZUSBURMRHZOZSZIZURTUAHZUBOZUCUDZHZUEZVBUTVCBUTVCUFVBUSUGUHUQVAUIUJVBUQVDVRUKVBUQUQUQVAULUQUMUNBAUOUNUP $.
$}
