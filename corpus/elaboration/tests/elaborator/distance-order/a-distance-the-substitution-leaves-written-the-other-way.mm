$( tests/elaborator/distance-order/a-distance-the-substitution-leaves-written-the-other-way, elaborated from tests/elaborator/distance-order.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.elaborator.distance-order.a-distance-the-substitution-leaves-written-the-other-way $p |- ( ( ( ( ( A e. CC /\ B e. CC ) /\ C e. RR ) /\ C = 3 ) /\ ( ( abs ` ( A - B ) ) + C ) = 5 ) -> ( ( abs ` ( B - A ) ) + 3 ) = 5 ) $=
    ( cc wcel wa cr c3 wceq cmin co cabs cfv caddc c5 simpr simpl syl id abssubd eqcomd oveq12d eqeq1d mpbid ) ADEZBDEZFZCGEZFZCHIZFZABJKZLMZCNKZOIZFZUOBAJKZLMZHNKZOIUKUOPUPUNUSOUPUMURCHNUPURUMUPBAUPUKUFUKUOQZUKUIUFUIUJQZUIUGUFUGUHQZUEUFPRRRUPUKUEUTUKUIUEVAUIUGUEVBUGUEUEUEUFQUESRRRRTUAUPUKUJUTUIUJPRUBUCUD $.
$}
