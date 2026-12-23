$( tests/stdlib/matrices/a-real-inverse-times-the-matrix, elaborated from tests/stdlib/matrices.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/proved.mm $]

${
  tests.stdlib.matrices.a-real-inverse-times-the-matrix $p |- ( ( ( A e. NN /\ B e. ( RR ^m ( ( 1 ... A ) X. ( 1 ... A ) ) ) ) /\ -. ( ( ( 1 ... A ) maDet CCfld ) ` B ) = 0 ) -> ( ( ( invr ` ( ( 1 ... A ) Mat CCfld ) ) ` B ) ( CCfld maMul <. ( 1 ... A ) , ( 1 ... A ) , ( 1 ... A ) >. ) B ) = ( 1r ` ( ( 1 ... A ) Mat RRfld ) ) ) $=
    ( cn wcel cr c1 cfz co cxp cmap wa ccnfld cmdat cfv cc0 wceq wn cfn fzfi a1i cc wss gmrcmapss simpl simpr syl sseldd wne wb df-ne mpbird gmcinvl ) ACDZBEFAGHZUNIZJHZDZKZBUNLMHZNZOPZQZKZUNBUNRDVCFASTVCUPUAUOJHZBUPVDUBVCUOUCTVCURUQURVBUDUMUQUEUFUGVCUTOUHZVBURVBUEVEVBUIVCUTOUJTUKUL $.
$}
