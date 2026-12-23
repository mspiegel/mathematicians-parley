$( tests/stdlib/numbers/a-conjugate-of-a-product, elaborated from tests/stdlib/numbers.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.stdlib.numbers.a-conjugate-of-a-product $p |- ( ( A e. CC /\ B e. CC ) -> ( * ` ( A x. B ) ) = ( ( * ` A ) x. ( * ` B ) ) ) $=
    ( cc wcel wa cmul co ccj cfv wceq simpl id syl simpr jca cjmul ) ACDZBCDZEZSABFGHIAHIBHIFGJSQRSQQQRKQLMQRNOABPM $.
$}
