$( tests/stdlib/divisibility/prime-divides-product, elaborated from tests/stdlib/divisibility.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.stdlib.divisibility.prime-divides-product $p |- ( ( ( ( A e. NN /\ A e. Prime ) /\ B e. ZZ ) /\ C e. ZZ ) -> ( A || ( B x. C ) <-> ( A || B \/ A || C ) ) ) $=
    ( cn wcel cprime wa cz w3a cmul co cdvds wbr wo wb simpl simpr syl 3jca euclemma ) ADEZAFEZGZBHEZGZCHEZGZUBUDUFIABCJKLMABLMACLMNOUGUBUDUFUGUEUBUEUFPZUEUCUBUCUDPUAUBQRRUGUEUDUHUCUDQRUEUFQSABCTR $.
$}
