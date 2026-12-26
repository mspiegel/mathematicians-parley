$( tests/notations/combined-functions/a-sum-of-functions, elaborated from tests/notations/combined-functions.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/proved.mm $]

${
  tests.notations.combined-functions.a-sum-of-functions $p |- ( ( ( ( ( ( A e. ~P RR /\ B e. ~P RR ) /\ C : A --> RR ) /\ D : B --> RR ) /\ E e. A ) /\ E e. B ) -> ( ( C oF + D ) ` E ) = ( ( C ` E ) + ( D ` E ) ) ) $=
    ( cr cpw wcel wa wf cvv w3a caddc cof co cfv wceq simpl id syl elex simpr jca 3jca gofval ) AFGZHZBUFHZIZAFCJZIZBFDJZIZEAHZIZEBHZIZAKHZBKHZIZUJULIZUNUPIZLECDMNOPECPEDPMOQUQUTVAVBUQURUSUQUGURUQUOUGUOUPRZUOUMUGUMUNRZUMUKUGUKULRZUKUIUGUIUJRZUIUGUGUGUHRUGSTTTTTAUFUATUQUHUSUQUOUHVCUOUMUHVDUMUKUHVEUKUIUHVFUGUHUBTTTTBUFUATUCUQUJULUQUOUJVCUOUMUJVDUMUKUJVEUIUJUBTTTUQUOULVCUOUMULVDUKULUBTTUCUQUNUPUQUOUNVCUMUNUBTUOUPUBUCUDABEMCDKKUET $.
$}
