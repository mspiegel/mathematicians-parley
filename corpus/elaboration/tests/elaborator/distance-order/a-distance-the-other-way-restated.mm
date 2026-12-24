$( tests/elaborator/distance-order/a-distance-the-other-way-restated, elaborated from tests/elaborator/distance-order.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.elaborator.distance-order.a-distance-the-other-way-restated $p |- ( ( ( A e. CC /\ B e. CC ) /\ ( abs ` ( A - B ) ) = 3 ) -> ( abs ` ( B - A ) ) = 3 ) $=
    ( cc wcel wa cmin co cabs cfv c3 wceq simpr eqcomd wb eqcom a1i simpl syl id abssubd eqeq2d bitrd bicomd mpbid ) ACDZBCDZEZABFGZHIZJKZEZJUIKZBAFGZHIZJKZUKUIJUGUJLMUKUOULUKUOJUNKZULUOUPNUKUNJOPUKUNUIJUKBAUKUGUFUGUJQZUEUFLRUKUGUEUQUGUEUEUEUFQUESRRTUAUBUCUD $.
$}
