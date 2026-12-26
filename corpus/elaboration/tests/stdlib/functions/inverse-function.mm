$( tests/stdlib/functions/inverse-function, elaborated from tests/stdlib/functions.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/proved.mm $]

${
  tests.stdlib.functions.inverse-function $p |- ( ( ( ( A e. _V /\ B e. _V ) /\ ( C : A --> B /\ C : A -1-1-> B ) ) /\ ( C " A ) = B ) -> `' C : B --> A ) $=
    ( cvv wcel wa wf wf1 cima wceq ccnv simpl simpr syl jca gf1cnvf ) ADEZBDEZFZABCGZABCHZFZFZCAIZBJZFZUAUEFBACKGUFUAUEUFUBUAUFUCUBUCUELSUBMNTUAMNUCUEMOABCPN $.
$}
