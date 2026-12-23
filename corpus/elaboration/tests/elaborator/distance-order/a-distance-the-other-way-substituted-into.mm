$( tests/elaborator/distance-order/a-distance-the-other-way-substituted-into, elaborated from tests/elaborator/distance-order.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.elaborator.distance-order.a-distance-the-other-way-substituted-into $p |- ( ( ( ( ( A e. CC /\ B e. CC ) /\ C e. RR ) /\ ( abs ` ( A - B ) ) = 3 ) /\ ( ( abs ` ( B - A ) ) + C ) = 5 ) -> ( 3 + C ) = 5 ) $=
    ( cc wcel wa cr cmin co cabs cfv c3 wceq caddc c5 simpr simpl syl eqcomd wb eqcom a1i id abssubd eqeq2d bitrd bicomd mpbid oveq1d eqeq1d ) ADEZBDEZFZCGEZFZABHIZJKZLMZFZBAHIZJKZCNIZOMZFZVCLCNIZOMUSVCPVDVBVEOVDVALCNVDLUQMZVALMZVDUQLVDUSURUSVCQZUOURPRSVDVGVFVDVGLVAMZVFVGVITVDVALUAUBVDVAUQLVDBAVDUSULVHUSUOULUOURQZUOUMULUMUNQZUKULPRRRVDUSUKVHUSUOUKVJUOUMUKVKUMUKUKUKULQUKUCRRRRUDUEUFUGUHUIUJUH $.
$}
