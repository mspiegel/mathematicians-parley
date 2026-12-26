$( tests/stdlib/sums/a-product-of-ones, elaborated from tests/stdlib/sums.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  $d A x $.
  $d M x $.
  tests.stdlib.sums.a-product-of-ones $p |- ( ( A e. _V /\ A e. Fin ) -> prod_ x e. A 1 = 1 ) $=
    ( cvv wcel cfn wa cM cuz cfv wss wo c1 cprod wceq simpr wi olc a1i mpd prod1 syl ) BCDZBEDZFZBGHIZJZUCKZBLAMLNUDUCUGUBUCOUCUGPUDUCUFQRSBAGTUA $.
$}
