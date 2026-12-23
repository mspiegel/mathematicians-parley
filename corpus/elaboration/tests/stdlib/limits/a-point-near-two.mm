$( tests/stdlib/limits/a-point-near-two, elaborated from tests/stdlib/limits.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/limits/punctured-interval-member.mm $]

${
  tests.stdlib.limits.a-point-near-two $p |- ( ( A e. RR /\ ( 0 < ( abs ` ( A - 2 ) ) /\ ( abs ` ( A - 2 ) ) < 1 ) ) -> A e. ( ( ( 2 - 1 ) (,) ( 2 + 1 ) ) \ { 2 } ) ) $=
    ( cr wcel cc0 c2 cmin co cabs cfv clt wbr c1 wa caddc cioo csn cdif simpl id syl 2re a1i jca 1re simpr stdlib.limits.punctured-interval-member ) ABCZDAEFGZHIZJKZUILJKZMZMZUGEBCZMZLBCZMZULMAELFGELNGOGEPQCUMUQULUMUOUPUMUGUNUMUGUGUGULRUGSTUNUMUAUBUCUPUMUDUBUCUGULUEUCAELUFT $.
$}
