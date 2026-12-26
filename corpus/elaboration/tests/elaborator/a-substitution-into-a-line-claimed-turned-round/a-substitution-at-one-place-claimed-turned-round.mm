$( tests/elaborator/a-substitution-into-a-line-claimed-turned-round/a-substitution-at-one-place-claimed-turned-round, elaborated from tests/elaborator/a-substitution-into-a-line-claimed-turned-round.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.elaborator.a-substitution-into-a-line-claimed-turned-round.a-substitution-at-one-place-claimed-turned-round $p |- ( ( ( ( ( A e. RR /\ B e. RR ) /\ C e. RR ) /\ B = 5 ) /\ ( A + B ) = ( C + B ) ) -> ( C + 5 ) = ( A + B ) ) $=
    ( cr wcel wa c5 wceq caddc co simpr simpl syl oveq2d eqeq2d mpbid eqcomd ) ADEZBDEZFZCDEZFZBGHZFZABIJZCBIJZHZFZUECGIJZUHUGUEUIHUDUGKUHUFUIUEUHBGCIUHUDUCUDUGLUBUCKMNOPQ $.
$}
