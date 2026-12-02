$( tests/stdlib/divisibility/odd-plus-odd, elaborated from tests/stdlib/divisibility.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/definitions.mm $]

${
  tests.stdlib.divisibility.odd-plus-odd $p |- ( ( ( ( A e. ZZ /\ ( A e. ZZ /\ -. 2 || A ) ) /\ B e. ZZ ) /\ ( B e. ZZ /\ -. 2 || B ) ) -> 2 || ( A + B ) ) $=
    ( cz wcel c2 cdvds wbr wn wa caddc co simpl simpr syl simprd jca opoe ) ACDZREAFGZHZIZIZBCDZIZUCEBFGZHZIZIZUAUGIEABJKFGUHUAUGUHRTUHUARUHUDUAUDUGLZUDUBUAUBUCLZRUAMZNZNZRTLNUHRTUMOPUHUCUFUHUGUCUDUGMZUCUFLNUHUCUFUNOPPABQN $.
$}
