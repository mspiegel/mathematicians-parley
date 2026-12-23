$( tests/stdlib/numbers/integer-step, elaborated from tests/stdlib/numbers.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.stdlib.numbers.integer-step $p |- ( ( ( A e. ZZ /\ B e. ZZ ) /\ A < B ) -> ( A + 1 ) <_ B ) $=
    ( cz wcel wa clt wbr c1 caddc co cle simpr wb simpl id syl jca zltp1le mpbid ) ACDZBCDZEZABFGZEZUCAHIJZBKGZUBUCLUDUBUCUFMUDTUAUDUBTUBUCNZUBTTTUANTOPPUDUBUAUGTUALPQABRPS $.
$}
