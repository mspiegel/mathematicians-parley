$( tests/stdlib/matrices/a-real-product-with-the-adjugate, elaborated from tests/stdlib/matrices.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/proved.mm $]

${
  tests.stdlib.matrices.a-real-product-with-the-adjugate $p |- ( ( A e. NN /\ B e. ( RR ^m ( ( 1 ... A ) X. ( 1 ... A ) ) ) ) -> ( B ( CCfld maMul <. ( 1 ... A ) , ( 1 ... A ) , ( 1 ... A ) >. ) ( ( ( 1 ... A ) maAdju CCfld ) ` B ) ) = ( ( ( ( 1 ... A ) X. ( 1 ... A ) ) X. { ( ( ( 1 ... A ) maDet CCfld ) ` B ) } ) oF x. ( 1r ` ( ( 1 ... A ) Mat RRfld ) ) ) ) $=
    ( cn wcel cr c1 cfz co cxp cmap wa cc ccnfld cmadu cfv cotp cmmul cmdat csn crefld cmat cur cmul cof wceq wss gmrcmapss a1i simpr sseldd wi simpl id syl gmcmadurid mpd ) ACDZBEFAGHZURIZJHZDZKZBLUSJHZDZBBURMNHZOZMURURURPZQHZHZUSBURMRHZOZSZIZURTUAHZUBOZUCUDZHZUEZVBUTVCBUTVCUFVBUSUGUHUQVAUIUJVBUQVDVRUKVBUQUQUQVAULUQUMUNBAUOUNUP $.
$}
