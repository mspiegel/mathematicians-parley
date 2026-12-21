$( tests/elaborator/a-conjunction-regrouped/a-conjunction-regrouped, elaborated from tests/elaborator/a-conjunction-regrouped.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/definitions.mm $]

${
  tests.elaborator.a-conjunction-regrouped.a-conjunction-regrouped $p |- ( ( ( A e. RR /\ B e. RR ) /\ ( 0 < A /\ ( 0 < B /\ A < B ) ) ) -> ( ( 0 < A /\ 0 < B ) /\ A < B ) ) $=
    ( cr wcel wa cc0 clt wbr simpr simpld simprd jca ) ACDZBCDZEZFAGHZFBGHZABGHZEZEZEZPQERUAPQUAPSOTIZJUAQRUAPSUBKZJLUAQRUCKL $.
$}
