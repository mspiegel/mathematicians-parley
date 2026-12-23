$( tests/notations/sums/a-product-scaled, elaborated from tests/notations/sums.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/sums/product-factor.mm $]

${
  $d A x $.
  tests.notations.sums.a-product-scaled $p |- ( ( A e. ~P ZZ /\ A e. Fin ) -> prod_ x e. A ( x x. 3 ) = ( ( 3 ^ ( # ` A ) ) x. prod_ x e. A x ) ) $=
    ( cz cpw wcel cfn wa c3 cv cmul co cprod chash cfv cexp wceq simpl id syl simpr jca 3z a1i stdlib.sums.product-factor ) BCDZEZBFEZGZUHHCEZGBAIZHJKALHBMNOKBUJALJKPUHUHUIUHUFUGUHUFUFUFUGQUFRSUFUGTUAUIUHUBUCUAABHUDS $.
$}
