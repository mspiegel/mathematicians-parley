$( tests/elaborator/a-phrase-of-four-slots/a-common-divisor-of-three-divides-the-last, elaborated from tests/elaborator/a-phrase-of-four-slots.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/definitions.mm $]

${
  tests.elaborator.a-phrase-of-four-slots.a-common-divisor-of-three-divides-the-last $p |- ( ( ( ( ( A e. ZZ /\ B e. ZZ ) /\ C e. ZZ ) /\ D e. ZZ ) /\ ( ( ( D e. ZZ /\ D || A ) /\ D || B ) /\ D || C ) ) -> D || C ) $=
    ( cz wcel wa cdvds wbr simpr wb biid a1i mpbid simprd ) AEFZBEFZGZCEFZGZDEFZGZUADAHIZGZDBHIZGZDCHIZGZGZUFUGUIUHUHUBUHJUHUHKUIUHLMNO $.
$}
