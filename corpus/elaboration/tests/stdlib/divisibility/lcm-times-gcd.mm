$( tests/stdlib/divisibility/lcm-times-gcd, elaborated from tests/stdlib/divisibility.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.stdlib.divisibility.lcm-times-gcd $p |- ( ( A e. ZZ /\ B e. ZZ ) -> ( ( A lcm B ) x. ( A gcd B ) ) = ( abs ` ( A x. B ) ) ) $=
    ( cz wcel wa clcm co cgcd cmul cabs cfv wceq simpl id syl simpr jca lcmgcd ) ACDZBCDZEZUAABFGABHGIGABIGJKLUASTUASSSTMSNOSTPQABRO $.
$}
