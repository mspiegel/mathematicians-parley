$( tests/stdlib/numbers/power-integer, elaborated from tests/stdlib/numbers.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.stdlib.numbers.power-integer $p |- ( ( A e. ZZ /\ B e. NN0 ) -> ( A ^ ( B + 1 ) ) e. ZZ ) $=
    ( cz wcel cn0 wa c1 caddc co cexp simpl id syl simpr 1nn0 a1i nn0addcld jca zexpcl ) ACDZBEDZFZTBGHIZEDZFAUCJICDUBTUDUBTTTUAKTLMUBBGTUANGEDUBOPQRAUCSM $.
$}
