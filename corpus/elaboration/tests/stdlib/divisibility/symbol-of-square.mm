$( tests/stdlib/divisibility/symbol-of-square, elaborated from tests/stdlib/divisibility.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/proved.mm $]

${
  tests.stdlib.divisibility.symbol-of-square $p |- ( ( ( A e. ZZ /\ B e. NN ) /\ ( A gcd B ) = 1 ) -> ( ( A ^ 2 ) /L B ) = 1 ) $=
    ( cz wcel cn wa cgcd co c1 wceq w3a c2 cexp clgs simpl id syl simpr 3jca glgssq ) ACDZBEDZFZABGHZIJZFZUAUBUEKALMHBNHIJUFUAUBUEUFUCUAUCUEOZUCUAUAUAUBOUAPQQUFUCUBUGUAUBRQUCUERSABTQ $.
$}
