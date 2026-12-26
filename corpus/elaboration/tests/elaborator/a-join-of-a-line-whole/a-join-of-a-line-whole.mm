$( tests/elaborator/a-join-of-a-line-whole/a-join-of-a-line-whole, elaborated from tests/elaborator/a-join-of-a-line-whole.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.elaborator.a-join-of-a-line-whole.a-join-of-a-line-whole $p |- ( ( ( ( ( A e. RR /\ B e. RR ) /\ C e. RR ) /\ 0 < A ) /\ ( 0 < B /\ 0 < C ) ) -> ( 0 < A /\ ( 0 < B /\ 0 < C ) ) ) $=
    ( cr wcel wa cc0 clt wbr simpl simpr syl jca ) ADEZBDEZFZCDEZFZGAHIZFZGBHIZGCHIZFZFZSUCUDTSTUCJRSKLTUCKM $.
$}
