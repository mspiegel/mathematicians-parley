$( tests/stdlib/divisibility/odd-minus-odd, elaborated from tests/stdlib/divisibility.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.stdlib.divisibility.odd-minus-odd $p |- ( ( ( ( A e. ZZ /\ ( A e. ZZ /\ -. 2 || A ) ) /\ B e. ZZ ) /\ ( B e. ZZ /\ -. 2 || B ) ) -> 2 || ( A - B ) ) $=
    ( cz wcel c2 cdvds wbr wn wa cmin co simpl simpr syl simprd jca omoe ) ACDZREAFGZHZIZIZBCDZIZUCEBFGZHZIZIZUAUGIEABJKFGUHUAUGUHRTUHUARUHUDUAUDUGLZUDUBUAUBUCLZRUAMZNZNZRTLNUHRTUMOPUHUCUFUHUGUCUDUGMZUCUFLNUHUCUFUNOPPABQN $.
$}
