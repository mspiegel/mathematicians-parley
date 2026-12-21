$( tests/notations/combined-functions/a-sum-of-functions, elaborated from tests/notations/combined-functions.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/proved.mm $]

${
  tests.notations.combined-functions.a-sum-of-functions $p |- ( ( ( ( ( ( A e. ~P RR /\ B e. ~P RR ) /\ C : A --> RR ) /\ D : B --> RR ) /\ E e. A ) /\ E e. B ) -> ( ( C oF + D ) ` E ) = ( ( C ` E ) + ( D ` E ) ) ) $=
    ( cr cpw wcel wa wf cvv w3a caddc cof co cfv wceq simpl id syl elex simpr jca 3jca gofval ) AFGZHZBUFHZIZAFCJZIZBFDJZIZEAHZIZEBHZIZAKHZBKHZIZUJULIZUNUPIZLECDMNOPECPEDPMOQUQUTVAVBUQURUSUQUGURUQUOUGUOUPRZUOUMUGUMUNRZUMUKUGUKULRZUKUIUGUIUJRZUIUGUGUGUHRUGSTTTTTAUFUATUQUHUSUQUOUHVCUOUMUHVDUMUKUHVEUKUIUHVFUGUHUBTTTTBUFUATUCUQUJULUQUOUJVCUOUMUJVDUMUKUJVEUIUJUBTTTUQUOULVCUOUMULVDUKULUBTTUCUQUNUPUQUOUNVCUMUNUBTUOUPUBUCUDABEMCDKKUET $.
$}
