$( tests/stdlib/geometry/signed-angle-size, elaborated from tests/stdlib/geometry.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.stdlib.geometry.signed-angle-size $p |- ( ( ( ( ( ( A e. CC /\ B e. CC ) /\ C e. CC ) /\ -. A = B ) /\ -. C = B ) /\ -. A = C ) -> ( abs ` ( ( A - B ) ang ( C - B ) ) ) = ( abs ` ( ( A - B ) ang ( C - B ) ) ) ) $=
    ( cmin co cang cabs cfv wceq cc wcel wa wn eqid a1i ) ABDEZCBDEZFEZGHZSIAJKBJKLCJKLABIMLCBIMLACIMLSNO $.
$}
