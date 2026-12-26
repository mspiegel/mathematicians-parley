$( tests/stdlib/geometry/line-uniqueness, elaborated from tests/stdlib/geometry.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/proved.mm $]

${
  $d A u $.
  $d B u $.
  $d C u $.
  $d D u $.
  tests.stdlib.geometry.line-uniqueness $p |- ( ( ( ( ( ( ( ( A e. CC /\ B e. CC ) /\ C e. CC ) /\ D e. CC ) /\ -. A = B ) /\ -. C = D ) /\ ( C = D \/ ( ( A - C ) / ( D - C ) ) e. RR ) ) /\ ( C = D \/ ( ( B - C ) / ( D - C ) ) e. RR ) ) -> { u e. CC | ( A = B \/ ( ( u - A ) / ( B - A ) ) e. RR ) } = { u e. CC | ( C = D \/ ( ( u - C ) / ( D - C ) ) e. RR ) } ) $=
    ( cc wcel wa wceq wn cmin co cdiv cr wo wne cv crab simpl id syl simpr jca wb df-ne a1i mpbird glineuniq ) BFGZCFGZHZDFGZHZEFGZHZBCIZJZHZDEIZJZHZUSBDKLZEDKLZMLZNGZOZHZUSCDKLZVCMLZNGZOZHZUOBCPZHZDEPZHZVFHZVKHUPAQZBKLCBKLMLNGOAFRUSVRDKLVCMLNGOAFRIVLVQVKVLVPVFVLVNVOVLUOVMVLUMUNVLUKULVLUIUJVLVGUIVGVKSZVGVAUIVAVFSZVAURUIURUTSZURUOUIUOUQSZUOUMUIUMUNSZUMUKUIUKULSZUKUIUIUIUJSUITUAUAUAUAUAUAUAVLVGUJVSVGVAUJVTVAURUJWAURUOUJWBUOUMUJWCUMUKUJWDUIUJUBUAUAUAUAUAUAUCVLVGULVSVGVAULVTVAURULWAURUOULWBUOUMULWCUKULUBUAUAUAUAUAUCVLVGUNVSVGVAUNVTVAURUNWAURUOUNWBUMUNUBUAUAUAUAUCVLVMUQVLVGUQVSVGVAUQVTVAURUQWAUOUQUBUAUAUAVMUQUDVLBCUEUFUGUCVLVOUTVLVGUTVSVGVAUTVTURUTUBUAUAVOUTUDVLDEUEUFUGUCVLVGVFVSVAVFUBUAUCVGVKUBUCABCDEUHUA $.
$}
