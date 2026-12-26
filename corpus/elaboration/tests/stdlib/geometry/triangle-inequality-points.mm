$( tests/stdlib/geometry/triangle-inequality-points, elaborated from tests/stdlib/geometry.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.stdlib.geometry.triangle-inequality-points $p |- ( ( ( A e. CC /\ B e. CC ) /\ C e. CC ) -> ( abs ` ( A - C ) ) <_ ( ( abs ` ( A - B ) ) + ( abs ` ( B - C ) ) ) ) $=
    ( cc wcel wa w3a cmin co cabs cfv caddc cle wbr simpl id syl simpr 3jca abs3dif ) ADEZBDEZFZCDEZFZUAUDUBGACHIJKABHIJKBCHIJKLIMNUEUAUDUBUEUCUAUCUDOZUCUAUAUAUBOUAPQQUCUDRUEUCUBUFUAUBRQSACBTQ $.
$}
