$( tests/elaborator/a-substitution-into-a-line-claimed-turned-round/a-substitution-at-one-place-claimed-turned-round, elaborated from tests/elaborator/a-substitution-into-a-line-claimed-turned-round.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/definitions.mm $]

${
  tests.elaborator.a-substitution-into-a-line-claimed-turned-round.a-substitution-at-one-place-claimed-turned-round $p |- ( ( ( ( ( A e. RR /\ B e. RR ) /\ C e. RR ) /\ B = 5 ) /\ ( A + B ) = ( C + B ) ) -> ( C + 5 ) = ( A + B ) ) $=
    ( cr wcel wa c5 wceq caddc co simpr simpl syl oveq2d eqeq2d mpbid eqcomd ) ADEZBDEZFZCDEZFZBGHZFZABIJZCBIJZHZFZUECGIJZUHUGUEUIHUDUGKUHUFUIUEUHBGCIUHUDUCUDUGLUBUCKMNOPQ $.
$}
