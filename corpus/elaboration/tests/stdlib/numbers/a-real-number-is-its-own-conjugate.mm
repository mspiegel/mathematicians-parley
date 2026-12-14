$( tests/stdlib/numbers/a-real-number-is-its-own-conjugate, elaborated from tests/stdlib/numbers.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/definitions.mm $]

${
  tests.stdlib.numbers.a-real-number-is-its-own-conjugate $p |- ( A e. RR -> ( * ` A ) = A ) $=
    ( cr wcel ccj cfv wceq id cjre syl ) ABCZJADEAFJGAHI $.
$}
