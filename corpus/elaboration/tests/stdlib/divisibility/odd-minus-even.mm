$( tests/stdlib/divisibility/odd-minus-even, elaborated from tests/stdlib/divisibility.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/proved.mm $]

${
  tests.stdlib.divisibility.odd-minus-even $p |- ( ( ( ( A e. ZZ /\ ( A e. ZZ /\ -. 2 || A ) ) /\ B e. ZZ ) /\ 2 || B ) -> ( ( A - B ) e. ZZ /\ -. 2 || ( A - B ) ) ) $=
    ( cz wcel c2 cdvds wbr wn wa cmin co simpl simpr syl simprd jca gomeo ) ACDZREAFGZHZIZIZBCDZIZEBFGZIZUAUCUEIZIABJKZCDEUHFGHIUFUAUGUFRTUFUARUFUDUAUDUELZUDUBUAUBUCLZRUAMZNZNZRTLNUFRTUMOPUFUCUEUFUDUCUIUBUCMNUDUEMPPABQN $.
$}
