$( tests/elaborator/a-join-of-a-line-whole/a-join-of-a-line-whole, elaborated from tests/elaborator/a-join-of-a-line-whole.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/definitions.mm $]

${
  tests.elaborator.a-join-of-a-line-whole.a-join-of-a-line-whole $p |- ( ( ( ( ( A e. RR /\ B e. RR ) /\ C e. RR ) /\ 0 < A ) /\ ( 0 < B /\ 0 < C ) ) -> ( 0 < A /\ ( 0 < B /\ 0 < C ) ) ) $=
    ( cr wcel wa cc0 clt wbr simpl simpr syl jca ) ADEZBDEZFZCDEZFZGAHIZFZGBHIZGCHIZFZFZSUCUDTSTUCJRSKLTUCKM $.
$}
