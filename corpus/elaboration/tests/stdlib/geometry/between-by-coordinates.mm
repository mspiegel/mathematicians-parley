$( tests/stdlib/geometry/between-by-coordinates, elaborated from tests/stdlib/geometry.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/proved.mm $]

${
  tests.stdlib.geometry.between-by-coordinates $p |- ( ( ( ( ( ( A e. RR /\ B e. RR ) /\ C e. RR ) /\ D e. RR ) /\ E e. RR ) /\ F e. RR ) -> ( ( ( A + ( _i x. B ) ) =/= ( C + ( _i x. D ) ) /\ ( ( ( E + ( _i x. F ) ) - ( C + ( _i x. D ) ) ) / ( ( A + ( _i x. B ) ) - ( C + ( _i x. D ) ) ) ) e. RR /\ ( ( ( E + ( _i x. F ) ) - ( C + ( _i x. D ) ) ) / ( ( A + ( _i x. B ) ) - ( C + ( _i x. D ) ) ) ) < 0 ) <-> ( ( ( A - C ) x. ( F - D ) ) = ( ( E - C ) x. ( B - D ) ) /\ ( ( ( A - C ) x. ( E - C ) ) + ( ( B - D ) x. ( F - D ) ) ) < 0 ) ) ) $=
    ( cr wcel wa ci cmul co caddc wne cmin cdiv cc0 clt wbr w3a wceq wb simpl id syl simpr jca gbetco ) AGHZBGHZIZCGHZIZDGHZIZEGHZIZFGHZIZUKULUNIZIZUPURIZIAJBKLZMLZCJDKLZMLZNEJFKLZMLZVFOLZVDVFOLZPLZGHVKQRSTACOLZFDOLZKLECOLZBDOLZKLUAVLVNKLVOVMKLMLQRSIUBUSVAVBUSUKUTUSUIUJUSUQUIUQURUCZUQUOUIUOUPUCZUOUMUIUMUNUCZUMUKUIUKULUCZUKUIUIUIUJUCUIUDUEUEUEUEUEUSUQUJVPUQUOUJVQUOUMUJVRUMUKUJVSUIUJUFUEUEUEUEUGUSULUNUSUQULVPUQUOULVQUOUMULVRUKULUFUEUEUEUSUQUNVPUQUOUNVQUMUNUFUEUEUGUGUSUPURUSUQUPVPUOUPUFUEUQURUFUGUGABCDEFUHUE $.
$}
