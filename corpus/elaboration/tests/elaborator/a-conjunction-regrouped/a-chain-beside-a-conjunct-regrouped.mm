$( tests/elaborator/a-conjunction-regrouped/a-chain-beside-a-conjunct-regrouped, elaborated from tests/elaborator/a-conjunction-regrouped.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/definitions.mm $]

${
  tests.elaborator.a-conjunction-regrouped.a-chain-beside-a-conjunct-regrouped $p |- ( ( ( A e. RR /\ B e. RR ) /\ ( -. B = 0 /\ ( 0 < A /\ A < 1 ) ) ) -> ( ( -. B = 0 /\ 0 < A ) /\ A < 1 ) ) $=
    ( cr wcel wa cc0 wceq wn clt wbr c1 simpr simpld simprd jca ) ACDZBCDZEZBFGZHZFAIJZAKIJZEZEZEZTUAEUBUETUAUETUCRUDLZMUEUAUBUETUCUFNZMOUEUAUBUGNO $.
$}
