$( tests/stdlib/counting/factorial-step, elaborated from tests/stdlib/counting.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.stdlib.counting.factorial-step $p |- ( A e. NN0 -> ( ! ` ( A + 1 ) ) = ( ( ! ` A ) x. ( A + 1 ) ) ) $=
    ( cn0 wcel c1 caddc co cfa cfv cmul wceq id facp1 syl ) ABCZNADEFZGHAGHOIFJNKALM $.
$}
