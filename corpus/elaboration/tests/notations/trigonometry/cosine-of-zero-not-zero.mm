$( tests/notations/trigonometry/cosine-of-zero-not-zero, elaborated from tests/notations/trigonometry.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.notations.trigonometry.cosine-of-zero-not-zero $p |- -. ( cos ` 0 ) = 0 $=
    ( cc0 ccos cfv wceq wn wtru wa c1 simpl cos0 a1i syl eqcomd simpr eqtrd cr wcel clt wbr wne 0re 0lt1 jca ltne neneqd pm2.21dd ex pm2.01d mptru ) ABCZADZEZFUKFUKULFUKGZHADULUMHUJAUMUJHUMFUJHDZFUKIUNFJKLMFUKNOUMHAUMAPQZAHRSZGHATUMUOUPUOUMUAKUPUMUBKUCAHUDLUEUFUGUHUI $.
$}
