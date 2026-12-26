$( tests/stdlib/geometry/plane-separation-crossing, elaborated from tests/stdlib/geometry.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/proved.mm $]

${
  $d A m $.
  $d B m $.
  $d C m $.
  $d D m $.
  tests.stdlib.geometry.plane-separation-crossing $p |- ( ( ( ( ( ( A e. CC /\ B e. CC ) /\ C e. CC ) /\ D e. CC ) /\ -. A = B ) /\ ( ( Im ` ( ( C - A ) / ( B - A ) ) ) x. ( Im ` ( ( D - A ) / ( B - A ) ) ) ) < 0 ) -> E. m e. CC ( ( A = B \/ ( ( m - A ) / ( B - A ) ) e. RR ) /\ ( C =/= m /\ ( ( D - m ) / ( C - m ) ) e. RR /\ ( ( D - m ) / ( C - m ) ) < 0 ) ) ) $=
    ( cc wcel wa wceq wn cmin co cdiv cim cfv cmul cc0 clt wbr wne cv cr wo w3a wrex simpl id syl simpr jca wb df-ne a1i mpbird gplanesepcross ) AFGZBFGZHZCFGZHZDFGZHZABIZJZHZCAKLZBAKLZMLZNOZDAKLZVGMLZNOZPLZQRSZHZVBABTZHZVNHVCEUAZAKLVGMLUBGUCCVRTDVRKLZCVRKLZMLZUBGWAQRSUDHEFUEVOVQVNVOVBVPVOUTVAVOURUSVOUPUQVOVEUPVEVNUFZVEVBUPVBVDUFZVBUTUPUTVAUFZUTURUPURUSUFZURUPUPUPUQUFUPUGUHUHUHUHUHVOVEUQWBVEVBUQWCVBUTUQWDUTURUQWEUPUQUIUHUHUHUHUJVOVEUSWBVEVBUSWCVBUTUSWDURUSUIUHUHUHUJVOVEVAWBVEVBVAWCUTVAUIUHUHUJVOVPVDVOVEVDWBVBVDUIUHVPVDUKVOABULUMUNUJVEVNUIUJEABCDUOUH $.
$}
