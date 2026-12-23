$( tests/stdlib/divisibility/mod-below, elaborated from tests/stdlib/divisibility.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/proved.mm $]

${
  tests.stdlib.divisibility.mod-below $p |- ( ( ( ( A e. RR /\ B e. RR ) /\ 0 <_ A ) /\ A < B ) -> ( A mod B ) = A ) $=
    ( cr wcel wa cc0 cle wbr clt cmo co wceq simpl id syl simpr jca gmodid ) ACDZBCDZEZFAGHZEZABIHZEZUAUBUDEZEABJKALUEUAUFUESTUEUCSUCUDMZUCUASUAUBMZUASSSTMSNOOOUEUCTUGUCUATUHSTPOOQUEUBUDUEUCUBUGUAUBPOUCUDPQQABRO $.
$}
