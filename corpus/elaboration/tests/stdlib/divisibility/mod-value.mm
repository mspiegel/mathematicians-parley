$( tests/stdlib/divisibility/mod-value, elaborated from tests/stdlib/divisibility.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/proved.mm $]

${
  tests.stdlib.divisibility.mod-value $p |- ( ( ( A e. RR /\ B e. RR ) /\ 0 < B ) -> ( A mod B ) = ( A - ( B x. ( |_ ` ( A / B ) ) ) ) ) $=
    ( cr wcel wa cc0 clt wbr w3a cmo co cdiv cfl cfv cmul cmin wceq simpl id syl simpr 3jca gmodval ) ACDZBCDZEZFBGHZEZUDUEUGIABJKABABLKMNOKPKQUHUDUEUGUHUFUDUFUGRZUFUDUDUDUERUDSTTUHUFUEUIUDUEUATUFUGUAUBABUCT $.
$}
