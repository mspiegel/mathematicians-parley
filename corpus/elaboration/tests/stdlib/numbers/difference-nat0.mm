$( tests/stdlib/numbers/difference-nat0, elaborated from tests/stdlib/numbers.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.stdlib.numbers.difference-nat0 $p |- ( ( ( A e. NN0 /\ B e. NN0 ) /\ A <_ B ) -> ( B - A ) e. NN0 ) $=
    ( cn0 wcel wa cle wbr w3a cmin co simpl id syl simpr 3jca nn0sub2 ) ACDZBCDZEZABFGZEZQRTHBAIJCDUAQRTUASQSTKZSQQQRKQLMMUASRUBQRNMSTNOABPM $.
$}
