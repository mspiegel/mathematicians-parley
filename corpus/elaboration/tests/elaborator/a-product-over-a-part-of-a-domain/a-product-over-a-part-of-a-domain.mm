$( tests/elaborator/a-product-over-a-part-of-a-domain/a-product-over-a-part-of-a-domain, elaborated from tests/elaborator/a-product-over-a-part-of-a-domain.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  $d a m x $.
  $d A a m x $.
  $d B a m x $.
  $d C a m x $.
  tests.elaborator.a-product-over-a-part-of-a-domain.a-product-over-a-part-of-a-domain $p |- ( ( ( ( ( ( A e. ~P ZZ /\ B e. ~P A ) /\ B e. Fin ) /\ C : A --> ZZ ) /\ A. x e. B x e. ZZ ) /\ A. x e. B ( C ` x ) e. ZZ ) -> prod_ x e. B ( x x. ( C ` x ) ) = ( prod_ x e. B x x. prod_ x e. B ( C ` x ) ) ) $=
    ( cz cpw wcel wa cfn wf cv wral cfv va cmul co cprod wceq simpl simpr syl cc wb vm id eleq1d cbvralvw bitr4i a1i mpbid r19.21bi zcn fveq2d fprodmul oveq12d cbvprodv eqeq1i oveq1i oveq2i eqtri eqeq2i bitri ) BEFZGZCBFZGZHZCIGZHZBEDJZHZAKZEGZACLZHZVLDMZEGZACLZHZCNKZVTDMZOPZNQZCVTNQZCWANQZOPZRZCVLVPOPZAQZCVLAQZCVPAQZOPZRZVSCVTWANVSVOVHVOVRSZVOVKVHVKVNSVKVIVHVIVJSVGVHTUAUAUAVSVTCGZHZVTEGZVTUBGVSWQNCVSVNWQNCLZVSVOVNWNVKVNTUAVNWRUCVSVNUDKZEGZUDCLWRVMWTAUDCVLWSRZVLWSEXAUEZUFUGWQWTNUDCVTWSRZVTWSEXCUEZUFUGUHUIUJUKVTULUAWPWAEGZWAUBGVSXENCVSVRXENCLZVOVRTVRXFUCVSVRWSDMZEGZUDCLXFVQXHAUDCXAVPXGEXAVLWSDXBUMZUFUGXEXHNUDCXCWAXGEXCVTWSDXDUMZUFUGUHUIUJUKWAULUAUNWGWMUCVSWGCWSXGOPZUDQZCWSUDQZCXGUDQZOPZRZWMWGXLWFRXPWCXLWFCWBXKNUDXCVTWSWAXGOXDXJUOUPUQWFXOXLWFXMWEOPXOWDXMWEOCVTWSNUDXDUPURWEXNXMOCWAXGNUDXJUPUSUTVAVBWMXLWLRXPWIXLWLCWHXKAUDXAVLWSVPXGOXBXIUOUPUQWLXOXLWLXMWKOPXOWJXMWKOCVLWSAUDXBUPURWKXNXMOCVPXGAUDXIUPUSUTVAVBUHUIUJ $.
$}
