$( tests/elaborator/real-arithmetic-trigonometry/a-cosine-of-zero, elaborated from tests/elaborator/real-arithmetic-trigonometry.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.elaborator.real-arithmetic-trigonometry.a-cosine-of-zero $p |- ( cos ` 0 ) = 1 $=
    ( cc0 ccos cfv c1 wceq wtru eqidd eqtrd fveq2d cos0 a1i eqtr4d mptru ) ABCZDEZFNDDFNDDFNNDFAABFAAAFAGZPHIOFJKHFDGZHQLM $.
$}
