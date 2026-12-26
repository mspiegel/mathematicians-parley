$( tests/notations/pairs/a-function-at-a-named-pair, elaborated from tests/notations/pairs.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  $d A z $.
  tests.notations.pairs.a-function-at-a-named-pair $p |- ( ( A : ( ZZ X. ZZ ) --> ZZ /\ A. z e. ( ZZ X. ZZ ) ( A ` z ) = 3 ) -> ( A ` <. 1 , 2 >. ) = 3 ) $=
    ( cz cxp wf cv cfv c3 wceq wral wa c1 c2 cop simpr wcel wi 1z a1i 2z jca opelxp sylibr id fveq2d eqeq1d rspcv syl mpd ) CCDZCBEZAFZBGZHIZAUJJZKZUOLMNZBGZHIZUKUOOUPUQUJPZUOUSQUPLCPZMCPZKUTUPVAVBVAUPRSVBUPTSUALMCCUBUCUNUSAUQUJULUQIZUMURHVCULUQBVCUDUEUFUGUHUI $.
$}
