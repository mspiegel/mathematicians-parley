$( tests/stdlib/geometry/distance-zero, elaborated from tests/stdlib/geometry.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/proved.mm $]

${
  tests.stdlib.geometry.distance-zero $p |- ( ( A e. CC /\ B e. CC ) -> ( ( abs ` ( A - B ) ) = 0 <-> A = B ) ) $=
    ( cc wcel wa cmin co cabs cfv cc0 wceq wb simpr wi simpl id syl gdist0 mpd ) ACDZBCDZEZUAABFGZHIZJKZABKZLZTUAMUBTUAUGNUBTTTUAOTPQABRQS $.
$}
