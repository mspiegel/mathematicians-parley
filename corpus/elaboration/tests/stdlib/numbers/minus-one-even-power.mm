$( tests/stdlib/numbers/minus-one-even-power, elaborated from tests/stdlib/numbers.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.stdlib.numbers.minus-one-even-power $p |- ( A e. ZZ -> ( -u 1 ^ ( 2 x. A ) ) = 1 ) $=
    ( cz wcel c1 cneg c2 cmul co cexp wceq id m1expeven syl ) ABCZNDEFAGHIHDJNKALM $.
$}
