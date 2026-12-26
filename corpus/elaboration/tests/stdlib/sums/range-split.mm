$( tests/stdlib/sums/range-split, elaborated from tests/stdlib/sums.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.stdlib.sums.range-split $p |- ( ( ( A e. ZZ /\ B e. ZZ ) /\ C e. ( A ... B ) ) -> ( A ... B ) = ( ( A ... C ) u. ( ( C + 1 ) ... B ) ) ) $=
    ( cz wcel wa cfz co c1 caddc cun wceq simpr fzsplit syl ) ADEZBDEZFZCABGHZEZFTSACGHCIJHBGHKLRTMCABNO $.
$}
