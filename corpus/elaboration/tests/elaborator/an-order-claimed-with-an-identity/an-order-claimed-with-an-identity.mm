$( tests/elaborator/an-order-claimed-with-an-identity/an-order-claimed-with-an-identity, elaborated from tests/elaborator/an-order-claimed-with-an-identity.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.elaborator.an-order-claimed-with-an-identity.an-order-claimed-with-an-identity $p |- ( ( ( A e. RR /\ B e. RR ) /\ A = B ) -> A <_ ( ( B / 1 ) ^ 1 ) ) $=
    ( cr wcel wa wceq c1 cdiv co cexp cle wbr simpl id syl simpr eqled cc recn div1 oveq1d exp1 eqtrd breq2d mpbird ) ACDZBCDZEZABFZEZABGHIZGJIZKLABKLUJABUJUHUFUHUIMZUHUFUFUFUGMUFNOOUHUIPQUJULBAKUJULBGJIZBUJUKBGJUJBRDZUKBFUJUGUOUJUHUGUMUFUGPZOZBSZOZBTOUAUJUOUNBFUSBUBOUCUDUE $.
$}
