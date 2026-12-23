$( tests/stdlib/numbers/integer-sign, elaborated from tests/stdlib/numbers.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/proved.mm $]

${
  tests.stdlib.numbers.integer-sign $p |- ( A e. ZZ -> ( A e. NN0 \/ -u A e. NN0 ) ) $=
    ( cz wcel cn0 cneg wo id gznn0neg syl ) ABCZJADCAEDCFJGAHI $.
$}
