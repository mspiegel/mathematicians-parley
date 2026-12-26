$( tests/elaborator/a-conjunction-regrouped/a-chain-beside-a-conjunct-regrouped, elaborated from tests/elaborator/a-conjunction-regrouped.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.elaborator.a-conjunction-regrouped.a-chain-beside-a-conjunct-regrouped $p |- ( ( ( A e. RR /\ B e. RR ) /\ ( -. B = 0 /\ ( 0 < A /\ A < 1 ) ) ) -> ( ( -. B = 0 /\ 0 < A ) /\ A < 1 ) ) $=
    ( cr wcel wa cc0 wceq wn clt wbr c1 simpr simpld simprd jca ) ACDZBCDZEZBFGZHZFAIJZAKIJZEZEZEZTUAEUBUETUAUETUCRUDLZMUEUAUBUETUCUFNZMOUEUAUBUGNO $.
$}
