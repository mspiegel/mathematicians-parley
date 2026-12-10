$( tests/stdlib/matrices/a-determinant-of-a-product, elaborated from tests/stdlib/matrices.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/proved.mm $]

${
  tests.stdlib.matrices.a-determinant-of-a-product $p |- ( ( ( A e. NN /\ B e. ( RR ^m ( ( 1 ... A ) X. ( 1 ... A ) ) ) ) /\ C e. ( RR ^m ( ( 1 ... A ) X. ( 1 ... A ) ) ) ) -> ( ( ( 1 ... A ) maDet RRfld ) ` ( B ( RRfld maMul <. ( 1 ... A ) , ( 1 ... A ) , ( 1 ... A ) >. ) C ) ) = ( ( ( ( 1 ... A ) maDet RRfld ) ` B ) x. ( ( ( 1 ... A ) maDet RRfld ) ` C ) ) ) $=
    ( cn wcel cr c1 cfz co cxp cmap wa crefld cotp cmmul cmdat cfv cmul wceq simpr wi simpl syl id gmdetmul mpd ) ADEZBFGAHIZUHJZKIZEZLZCUJEZLZUMBCMUHUHUHNZOIZIZUHMPIZQZBURQZCURQZRIZSZULUMTUNUKUMVCUAZUNULUKULUMUBZUGUKTUCUNUGUKVDUAUNULUGVEULUGUGUGUKUBUGUDUCUCBCAUEUCUFUF $.
$}
