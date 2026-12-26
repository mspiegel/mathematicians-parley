$( tests/stdlib/divisibility/mod-less, elaborated from tests/stdlib/divisibility.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/proved.mm $]

${
  tests.stdlib.divisibility.mod-less $p |- ( ( A e. ZZ /\ B e. NN ) -> ( A mod B ) < B ) $=
    ( cz wcel cn wa cmo co clt wbr simpl id syl simpr jca gzmodlt ) ACDZBEDZFZSABGHBIJSQRSQQQRKQLMQRNOABPM $.
$}
