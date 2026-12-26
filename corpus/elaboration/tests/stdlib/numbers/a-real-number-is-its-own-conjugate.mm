$( tests/stdlib/numbers/a-real-number-is-its-own-conjugate, elaborated from tests/stdlib/numbers.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.stdlib.numbers.a-real-number-is-its-own-conjugate $p |- ( A e. RR -> ( * ` A ) = A ) $=
    ( cr wcel ccj cfv wceq id cjre syl ) ABCZJADEAFJGAHI $.
$}
