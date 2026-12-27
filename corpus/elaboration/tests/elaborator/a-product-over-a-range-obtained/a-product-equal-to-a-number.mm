$( tests/elaborator/a-product-over-a-range-obtained/a-product-equal-to-a-number, elaborated from tests/elaborator/a-product-over-a-range-obtained.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  $d m x $.
  $d A m x $.
  $d B m x $.
  tests.elaborator.a-product-over-a-range-obtained.a-product-equal-to-a-number $p |- ( ( ( ( A e. ~P ZZ /\ A e. Fin ) /\ B e. ZZ ) /\ prod_ x e. A x = B ) -> E. m e. NN0 ( ( # ` A ) = m /\ prod_ x e. A x = B ) ) $=
    ( cz cpw wcel cfn wa cv cprod wceq chash cfv cn0 wrex simpl simpr syl hashcl eqidd jca id eqeq2d anbi1d rspcev ) BEFZGZBHGZIZCEGZIZBAJZAKZCLZIZBMNZOGZUQUQLZUOIZIUQDJZLZUOIZDOPUPURUTUPUIURUPULUIULUOQULUJUIUJUKQUHUIRSSBTSUPUSUOUPUQUAULUORUBUBVCUTDUQOVAUQLZVBUSUOVDVAUQUQVDUCUDUEUFS $.
$}
