$( tests/stdlib/divisibility/gcd-mod, elaborated from tests/stdlib/divisibility.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.stdlib.divisibility.gcd-mod $p |- ( ( A e. ZZ /\ B e. NN ) -> ( ( A mod B ) gcd B ) = ( A gcd B ) ) $=
    ( cz wcel cn wa cmo co cgcd wceq simpl id syl simpr jca modgcd ) ACDZBEDZFZSABGHBIHABIHJSQRSQQQRKQLMQRNOABPM $.
$}
