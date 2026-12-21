$( tests/stdlib/limits/a-point-near-two, elaborated from tests/stdlib/limits.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/limits/punctured-interval-member.mm $]

${
  tests.stdlib.limits.a-point-near-two $p |- ( ( A e. RR /\ ( 0 < ( abs ` ( A - 2 ) ) /\ ( abs ` ( A - 2 ) ) < 1 ) ) -> A e. ( ( ( 2 - 1 ) (,) ( 2 + 1 ) ) \ { 2 } ) ) $=
    ( cr wcel cc0 c2 cmin co cabs cfv clt wbr c1 wa caddc cioo csn cdif simpl id syl 2re a1i jca 1re simpr stdlib.limits.punctured-interval-member ) ABCZDAEFGZHIZJKZUILJKZMZMZUGEBCZMZLBCZMZULMAELFGELNGOGEPQCUMUQULUMUOUPUMUGUNUMUGUGUGULRUGSTUNUMUAUBUCUPUMUDUBUCUGULUEUCAELUFT $.
$}
