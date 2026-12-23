$( tests/stdlib/numbers/reciprocal-order-strict, elaborated from tests/stdlib/numbers.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.stdlib.numbers.reciprocal-order-strict $p |- ( ( ( ( A e. RR /\ 0 < A ) /\ B e. RR ) /\ 0 < B ) -> ( A < B <-> ( 1 / B ) < ( 1 / A ) ) ) $=
    ( cr wcel cc0 clt wbr wa c1 cdiv co wb simpl id syl simpr jca ltrec ) ACDZEAFGZHZBCDZHZEBFGZHZUAUBUDHZHABFGIBJKIAJKFGLUEUAUFUESTUEUCSUCUDMZUCUASUAUBMZUASSSTMSNOOOUEUCTUGUCUATUHSTPOOQUEUBUDUEUCUBUGUAUBPOUCUDPQQABRO $.
$}
