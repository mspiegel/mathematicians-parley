$( tests/stdlib/geometry/triangle-inequality-strict, elaborated from tests/stdlib/geometry.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/geometry/triangle-inequality-strict.mm $]

${
  tests.stdlib.geometry.triangle-inequality-strict $p |- ( ( ( ( A e. CC /\ B e. CC ) /\ C e. CC ) /\ ( ( ( -. A = B /\ -. B = C ) /\ -. A = C ) /\ -. ( ( C - A ) / ( B - A ) ) e. RR ) ) -> ( abs ` ( A - C ) ) < ( ( abs ` ( A - B ) ) + ( abs ` ( B - C ) ) ) ) $=
    ( cc wcel wa wceq wn cmin co cdiv cr cabs cfv caddc clt wbr simpl id syl simpr jca stdlib.geometry.triangle-inequality-strict ) ADEZBDEZFZCDEZFZABGZHZBCGZHZFZACGZHZFZCAIJZBAIJZKJZLEZHZFZFZVCACIJMNABIJMNBCIJMNOJPQVCUHVBVCUFUGVCUDUEVCUHUDUHVBRZUHUFUDUFUGRZUFUDUDUDUERUDSTTTVCUHUEVDUHUFUEVEUDUEUATTUBVCUHUGVDUFUGUATUBUHVBUAUBABCUCT $.
$}
