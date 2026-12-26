$( tests/stdlib/geometry/distance-positive, elaborated from tests/stdlib/geometry.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/proved.mm $]

${
  tests.stdlib.geometry.distance-positive $p |- ( ( ( A e. CC /\ B e. CC ) /\ -. A = B ) -> 0 < ( abs ` ( A - B ) ) ) $=
    ( cc wcel wa wceq wn wne cc0 cmin co cabs cfv clt wbr simpr wb df-ne a1i mpbird wi simpl syl id gdistpos mpd ) ACDZBCDZEZABFZGZEZABHZIABJKZLMZNOZULUMUKUIUKPUMUKQULABRSTULUHUMUPUAZULUIUHUIUKUBZUGUHPUCULUGUHUQUAULUIUGURUIUGUGUGUHUBUGUDUCUCABUEUCUFUF $.
$}
