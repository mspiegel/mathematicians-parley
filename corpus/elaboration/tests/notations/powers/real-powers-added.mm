$( tests/notations/powers/real-powers-added, elaborated from tests/notations/powers.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.notations.powers.real-powers-added $p |- ( ( ( ( A e. RR /\ 0 < A ) /\ B e. RR ) /\ C e. RR ) -> ( A ^c ( B + C ) ) = ( ( A ^c B ) x. ( A ^c C ) ) ) $=
    ( cr wcel cc0 clt wbr wa cc wne w3a caddc co ccxp cmul wceq simpl id syl recn wn 0re a1i simpr gtned neneqd wb df-ne mpbird jca 3jca cxpadd ) ADEZFAGHZIZBDEZIZCDEZIZAJEZAFKZIZBJEZCJEZLABCMNONABONACONPNQUTVCVDVEUTVAVBUTUNVAUTURUNURUSRZURUPUNUPUQRZUPUNUNUNUORUNSTTTAUATUTVBAFQZUBZUTAFUTFAFDEUTUCUDUTURUOVFURUPUOVGUNUOUETTUFUGVBVIUHUTAFUIUDUJUKUTUQVDUTURUQVFUPUQUETBUATUTUSVEURUSUECUATULABCUMT $.
$}
