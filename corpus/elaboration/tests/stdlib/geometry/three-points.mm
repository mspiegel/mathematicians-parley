$( tests/stdlib/geometry/three-points, elaborated from tests/stdlib/geometry.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/proved.mm $]

${
  $d j k m $.
  tests.stdlib.geometry.three-points $p |- E. m e. CC E. k e. CC E. j e. CC ( ( ( -. m = k /\ -. k = j ) /\ -. m = j ) /\ -. ( ( j - m ) / ( k - m ) ) e. RR ) $=
    ( cv wceq wn wa cmin co cdiv cr wcel cc wrex wtru gthreepts a1i mptru ) CDZBDZEZFZTADZEZFZGZSUCEZFZGZUCSHIZTSHIZJIZKLZFZGZAMNZBMNZCMNZUROCBAPQR $.
$}
