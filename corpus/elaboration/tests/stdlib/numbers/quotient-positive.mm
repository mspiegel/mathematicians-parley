$( tests/stdlib/numbers/quotient-positive, elaborated from tests/stdlib/numbers.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.stdlib.numbers.quotient-positive $p |- ( ( ( ( A e. RR /\ B e. RR ) /\ 0 < A ) /\ 0 < B ) -> 0 < ( A / B ) ) $=
    ( cr wcel wa cc0 clt wbr cdiv co simpl id syl simpr jca divgt0 ) ACDZBCDZEZFAGHZEZFBGHZEZQTEZRUBEZEFABIJGHUCUDUEUCQTUCUAQUAUBKZUASQSTKZSQQQRKQLMMMUCUATUFSTNMOUCRUBUCUARUFUASRUGQRNMMUAUBNOOABPM $.
$}
