$( tests/stdlib/geometry/points-apart-by-coordinates, elaborated from tests/stdlib/geometry.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/proved.mm $]

${
  tests.stdlib.geometry.points-apart-by-coordinates $p |- ( ( ( ( ( ( ( ( A e. CC /\ B e. CC ) /\ C e. RR ) /\ D e. RR ) /\ E e. RR ) /\ F e. RR ) /\ A = ( C + ( _i x. D ) ) ) /\ B = ( E + ( _i x. F ) ) ) -> ( -. A = B <-> -. <. C , D >. = <. E , F >. ) ) $=
    ( cc wcel wa cr ci cmul co caddc wceq wne cop wb wn simpl simpr syl jca wi gptapart mpd df-ne a1i bibi12d mpbid ) AGHZBGHZIZCJHZIZDJHZIZEJHZIZFJHZIZACKDLMZNMZOZIZBEKFLMZNMZOZIZABPZCDQZEFQZPZRZABOZSZVKVLOZSZRVIVDVHIZVNVIVDVHVIVEVDVEVHTZVAVDUAUBVEVHUAUCVIUNUPIZURUTIZIVSVNUDVIWAWBVIUNUPVIVEUNVTVEVAUNVAVDTZVAUSUNUSUTTZUSUQUNUQURTZUQUOUNUOUPTUMUNUAUBUBUBUBUBVIVEUPVTVEVAUPWCVAUSUPWDUSUQUPWEUOUPUAUBUBUBUBUCVIURUTVIVEURVTVEVAURWCVAUSURWDUQURUAUBUBUBVIVEUTVTVEVAUTWCUSUTUAUBUBUCUCABCDEFUEUBUFVIVJVPVMVRVJVPRVIABUGUHVMVRRVIVKVLUGUHUIUJ $.
$}
