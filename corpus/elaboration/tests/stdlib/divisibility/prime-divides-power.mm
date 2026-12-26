$( tests/stdlib/divisibility/prime-divides-power, elaborated from tests/stdlib/divisibility.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.stdlib.divisibility.prime-divides-power $p |- ( ( ( ( A e. NN /\ A e. Prime ) /\ B e. ZZ ) /\ C e. NN ) -> ( A || ( B ^ C ) <-> A || B ) ) $=
    ( cn wcel cprime wa cz w3a cexp co cdvds wbr wb simpl simpr syl 3jca prmdvdsexp ) ADEZAFEZGZBHEZGZCDEZGZUAUCUEIABCJKLMABLMNUFUAUCUEUFUDUAUDUEOZUDUBUAUBUCOTUAPQQUFUDUCUGUBUCPQUDUEPRBACSQ $.
$}
