$( tests/stdlib/geometry/triangle-equality-between, elaborated from tests/stdlib/geometry.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/geometry/triangle-equality-between.mm $]

${
  tests.stdlib.geometry.triangle-equality-between $p |- ( ( ( ( ( ( A e. CC /\ B e. CC ) /\ C e. CC ) /\ -. A = B ) /\ -. B = C ) /\ ( ( abs ` ( A - B ) ) + ( abs ` ( B - C ) ) ) = ( abs ` ( A - C ) ) ) -> ( A =/= B /\ ( ( C - B ) / ( A - B ) ) e. RR /\ ( ( C - B ) / ( A - B ) ) < 0 ) ) $=
    ( cc wcel wa wceq wn cmin co cabs cfv caddc wne cdiv cr cc0 clt wbr w3a simpl id syl simpr jca stdlib.geometry.triangle-equality-between ) ADEZBDEZFZCDEZFZABGZHZFZBCGZHZFZABIJZKLZBCIJZKLZMJZACIJZKLZGZFZVFABNCBIJZUROJZPEVHQRSTVFUQVEVFUNUPVFUKUMVFUIUJVFUGUHVFUQUGUQVEUAZUQUNUGUNUPUAZUNUKUGUKUMUAZUKUIUGUIUJUAZUIUGUGUGUHUAUGUBUCUCUCUCUCVFUQUHVIUQUNUHVJUNUKUHVKUKUIUHVLUGUHUDUCUCUCUCUEVFUQUJVIUQUNUJVJUNUKUJVKUIUJUDUCUCUCUEVFUQUMVIUQUNUMVJUKUMUDUCUCUEVFUQUPVIUNUPUDUCUEUQVEUDUEABCUFUC $.
$}
