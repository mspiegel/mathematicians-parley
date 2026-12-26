$( tests/elaborator/a-phrase-of-four-slots/a-shared-divisor-of-three-divides-the-last, elaborated from tests/elaborator/a-phrase-of-four-slots.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.elaborator.a-phrase-of-four-slots.a-shared-divisor-of-three-divides-the-last $p |- ( ( ( ( ( A e. ZZ /\ B e. ZZ ) /\ C e. ZZ ) /\ D e. ZZ ) /\ ( ( ( D e. ZZ /\ D || A ) /\ D || B ) /\ D || C ) ) -> D || C ) $=
    ( cz wcel wa cdvds wbr simpr wb biid a1i mpbid simprd ) AEFZBEFZGZCEFZGZDEFZGZUADAHIZGZDBHIZGZDCHIZGZGZUFUGUIUHUHUBUHJUHUHKUIUHLMNO $.
$}
