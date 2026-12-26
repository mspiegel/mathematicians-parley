$( tests/elaborator/listed-sets-in-any-order/a-pair-paired-by-the-rest-of-the-claim, elaborated from tests/elaborator/listed-sets-in-any-order.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.elaborator.listed-sets-in-any-order.a-pair-paired-by-the-rest-of-the-claim $p |- ( ( ( A e. _V /\ B e. _V ) /\ C e. _V ) -> ( A e. { B , C } <-> ( A = C \/ A = B ) ) ) $=
    ( cvv wcel wa cpr wceq wo wb simpl id syl elprg prcom a1i eleq2d bibi1d mpbid ) ADEZBDEZFZCDEZFZACBGZEZACHZABHZIZJZABCGZEZUIJUDTUJUDUBTUBUCKUBTTTUAKTLMMACBDNMUDUFULUIUDUEUKAUEUKHUDCBOPQRS $.
$}
