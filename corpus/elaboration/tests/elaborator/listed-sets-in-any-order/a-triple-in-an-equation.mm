$( tests/elaborator/listed-sets-in-any-order/a-triple-in-an-equation, elaborated from tests/elaborator/listed-sets-in-any-order.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/sets/subset-antisymmetric.mm $]

${
  tests.elaborator.listed-sets-in-any-order.a-triple-in-an-equation $p |- ( ( ( ( ( ( A e. _V /\ B e. _V ) /\ C e. _V ) /\ D e. _V ) /\ { B , C , D } C_ A ) /\ A C_ { B , C , D } ) -> { C , D , B } = A ) $=
    ( cvv wcel wa ctp wss wceq tpex a1i simpl id syl jca simpr stdlib.sets.subset-antisymmetric tpcomb tpcoma eqtrd eqcomd eqeq1d mpbid ) AEFZBEFZGZCEFZGZDEFZGZBCDHZAIZGZAULIZGZULAJZCDBHZAJUPULEFZUEGZUMGZUOGUQUPVAUOUPUTUMUPUSUEUSUPBCDKLUPUNUEUNUOMZUNUKUEUKUMMUKUIUEUIUJMUIUGUEUGUHMUGUEUEUEUFMUENOOOOOPUPUNUMVBUKUMQOPUNUOQPULAROUPULURAUPURULUPURCBDHZULURVCJUPCDBSLVCULJUPCBDTLUAUBUCUD $.
$}
