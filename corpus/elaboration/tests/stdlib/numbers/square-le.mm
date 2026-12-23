$( tests/stdlib/numbers/square-le, elaborated from tests/stdlib/numbers.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.stdlib.numbers.square-le $p |- ( ( ( ( A e. RR /\ B e. RR ) /\ 0 <_ A ) /\ 0 <_ B ) -> ( A <_ B <-> ( A ^ 2 ) <_ ( B ^ 2 ) ) ) $=
    ( cr wcel wa cc0 cle wbr c2 cexp co wb simpl id syl simpr jca le2sq ) ACDZBCDZEZFAGHZEZFBGHZEZSUBEZTUDEZEABGHAIJKBIJKGHLUEUFUGUESUBUEUCSUCUDMZUCUASUAUBMZUASSSTMSNOOOUEUCUBUHUAUBPOQUETUDUEUCTUHUCUATUISTPOOUCUDPQQABRO $.
$}
