$( tests/elaborator/a-phrase-with-slots-side-by-side/equal-legged-from-its-sides, elaborated from tests/elaborator/a-phrase-with-slots-side-by-side.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.elaborator.a-phrase-with-slots-side-by-side.equal-legged-from-its-sides $p |- ( ( ( ( A e. CC /\ B e. CC ) /\ C e. CC ) /\ ( abs ` ( A - B ) ) = ( abs ` ( A - C ) ) ) -> ( abs ` ( A - B ) ) = ( abs ` ( A - C ) ) ) $=
    ( cc wcel wa cmin co cabs cfv wceq simpr wb biid a1i mpbid ) ADEZBDEZFZCDEZFZABGHZIJZACGHZIJZKZFZUFUFUAUFLUFUFMUGUFNOP $.
$}
