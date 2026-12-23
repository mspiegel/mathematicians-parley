$( tests/stdlib/numbers/abs-one, elaborated from tests/stdlib/numbers.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.stdlib.numbers.abs-one $p |- ( abs ` 1 ) = 1 $=
    ( c1 cabs cfv wceq wtru abs1 a1i mptru ) ABCZADZJEFGH $.
$}
