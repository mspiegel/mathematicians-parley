$( tests/elaborator/listed-sets-in-any-order/four-in-an-equation, elaborated from tests/elaborator/listed-sets-in-any-order.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/proved.mm $]
$[ stdlib/sets/subset-antisymmetric.mm $]

${
  tests.elaborator.listed-sets-in-any-order.four-in-an-equation $p |- ( ( ( ( ( ( ( A e. _V /\ B e. _V ) /\ C e. _V ) /\ D e. _V ) /\ E e. _V ) /\ ( { B , C , D } u. { E } ) C_ A ) /\ A C_ ( { B , C , D } u. { E } ) ) -> A = ( { E , C , B } u. { D } ) ) $=
    ( cvv wcel wa ctp csn cun wss wceq simpl id syl tpex a1i snex jca unexg simpr stdlib.sets.subset-antisymmetric tpcoma tpcomb eqtrd uneq1d gtpsnswap eqcomd eqeq2d mpbid ) AFGZBFGZHZCFGZHZDFGZHZEFGZHZBCDIZEJZKZALZHZAVCLZHZAVCMZAECBIZDJZKZMVGULVCFGZHZVFHZVDHVHVGVNVDVGVMVFVGULVLVGVEULVEVFNZVEUTULUTVDNUTURULURUSNURUPULUPUQNUPUNULUNUONUNULULULUMNULOPPPPPPVGVAFGZVBFGZHVLVGVPVQVPVGBCDQRVQVGESRTVAVBFFUAPTVEVFUBTVGVEVDVOUTVDUBPTAVCUCPVGVCVKAVGVKVCVGVKBCEIZVJKZVCVGVIVRVJVGVICEBIZVRVIVTMVGECBUDRVGVTCBEIZVRVTWAMVGCEBUERWAVRMVGCBEUDRUFUFUGVSVCMVGBCEDUHRUFUIUJUK $.
$}
