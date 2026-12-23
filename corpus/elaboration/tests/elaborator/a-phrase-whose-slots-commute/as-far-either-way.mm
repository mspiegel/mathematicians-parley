$( tests/elaborator/a-phrase-whose-slots-commute/as-far-either-way, elaborated from tests/elaborator/a-phrase-whose-slots-commute.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.elaborator.a-phrase-whose-slots-commute.as-far-either-way $p |- ( ( ( ( A e. CC /\ B e. CC ) /\ C e. CC ) /\ ( abs ` ( A - C ) ) = ( abs ` ( B - C ) ) ) -> ( abs ` ( B - C ) ) = ( abs ` ( A - C ) ) ) $=
    ( cc wcel wa cmin co cabs cfv wceq simpr wb eqcom a1i bicomd mpbid ) ADEZBDEZFZCDEZFZACGHZIJZBCGHZIJZKZFZUGUFUDKZUBUGLUHUIUGUIUGMUHUFUDNOPQ $.
$}
