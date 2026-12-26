$( tests/stdlib/geometry/collinear-by-coordinates, elaborated from tests/stdlib/geometry.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/proved.mm $]

${
  tests.stdlib.geometry.collinear-by-coordinates $p |- ( ( ( ( ( ( A e. RR /\ B e. RR ) /\ C e. RR ) /\ D e. RR ) /\ E e. RR ) /\ F e. RR ) -> ( ( ( A + ( _i x. B ) ) = ( C + ( _i x. D ) ) \/ ( ( ( E + ( _i x. F ) ) - ( A + ( _i x. B ) ) ) / ( ( C + ( _i x. D ) ) - ( A + ( _i x. B ) ) ) ) e. RR ) <-> ( ( C - A ) x. ( F - B ) ) = ( ( E - A ) x. ( D - B ) ) ) ) $=
    ( cr wcel wa ci cmul co caddc wceq cmin cdiv wo wb simpl id syl simpr jca gcolco ) AGHZBGHZIZCGHZIZDGHZIZEGHZIZFGHZIZUGUHUJIZIZULUNIZIAJBKLZMLZCJDKLZMLZNEJFKLMLUTOLVBUTOLPLGHQCAOLFBOLKLEAOLDBOLKLNRUOUQURUOUGUPUOUEUFUOUMUEUMUNSZUMUKUEUKULSZUKUIUEUIUJSZUIUGUEUGUHSZUGUEUEUEUFSUETUAUAUAUAUAUOUMUFVCUMUKUFVDUKUIUFVEUIUGUFVFUEUFUBUAUAUAUAUCUOUHUJUOUMUHVCUMUKUHVDUKUIUHVEUGUHUBUAUAUAUOUMUJVCUMUKUJVDUIUJUBUAUAUCUCUOULUNUOUMULVCUKULUBUAUMUNUBUCUCABCDEFUDUA $.
$}
