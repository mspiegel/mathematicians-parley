$( tests/stdlib/numbers/minus-one-odd-power, elaborated from tests/stdlib/numbers.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.stdlib.numbers.minus-one-odd-power $p |- ( ( A e. ZZ /\ ( A e. ZZ /\ -. 2 || A ) ) -> ( -u 1 ^ A ) = -u 1 ) $=
    ( cz wcel c2 cdvds wbr wn wa c1 cneg cexp co wceq simpr simpl syl simprd jca m1expo ) ABCZTDAEFZGZHZHZUCIJZAKLUEMUDTUBUDUCTTUCNZTUBOPUDTUBUFQRASP $.
$}
