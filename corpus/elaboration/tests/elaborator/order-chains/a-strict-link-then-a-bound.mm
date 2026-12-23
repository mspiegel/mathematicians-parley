$( tests/elaborator/order-chains/a-strict-link-then-a-bound, elaborated from tests/elaborator/order-chains.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.elaborator.order-chains.a-strict-link-then-a-bound $p |- ( ( ( ( ( ( ( A e. RR /\ B e. RR ) /\ C e. RR ) /\ D e. RR ) /\ A < B ) /\ B <_ C ) /\ C < D ) -> A < D ) $=
    ( cr wcel wa clt wbr cle cxr simpl simpr syl ltrelxr brel simpld simprd lerelxr xrltletrd xrlttrd ) AEFZBEFZGZCEFZGZDEFZGZABHIZGZBCJIZGZCDHIZGZACDUNAKFZCKFZUNACHIZUOUPGZUNABCUNUOBKFZUNUIUOUSGZUNULUIULUMLZULUJUIUJUKLZUHUIMZNZNZABKKHOPZNZQZUNUOUSVGRZUNUSUPUNUKUSUPGZUNULUKVAUJUKMZNZBCKKJSPZNZRZVEVLTZACKKHOPZNZQUNUOUPVRRUNUPDKFZUNUMUPVSGULUMMZCDKKHOPNRVPVTUA $.
$}
