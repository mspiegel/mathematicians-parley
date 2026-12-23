$( tests/elaborator/chains/chain-by-join, elaborated from tests/elaborator/chains.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.elaborator.chains.chain-by-join $p |- ( ( ( ( ( ( ( A e. RR /\ B e. RR ) /\ C e. RR ) /\ D e. RR ) /\ A = B ) /\ B = C ) /\ C = D ) -> ( ( A = B /\ B = C ) /\ C = D ) ) $=
    ( cr wcel wa wceq simpl simpr syl jca ) AEFZBEFZGZCEFZGZDEFZGZABHZGZBCHZGZCDHZGZTUBGUDUETUBUEUCTUCUDIZUCUATUAUBISTJKKUEUCUBUFUAUBJKLUCUDJL $.
$}
