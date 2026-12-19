$( tests/elaborator/a-phrase-whose-slots-commute/as-far-either-way, elaborated from tests/elaborator/a-phrase-whose-slots-commute.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/definitions.mm $]

${
  tests.elaborator.a-phrase-whose-slots-commute.as-far-either-way $p |- ( ( ( ( A e. CC /\ B e. CC ) /\ C e. CC ) /\ ( abs ` ( A - C ) ) = ( abs ` ( B - C ) ) ) -> ( abs ` ( B - C ) ) = ( abs ` ( A - C ) ) ) $=
    ( cc wcel wa cmin co cabs cfv wceq simpr wb eqcom a1i bicomd mpbid ) ADEZBDEZFZCDEZFZACGHZIJZBCGHZIJZKZFZUGUFUDKZUBUGLUHUIUGUIUGMUHUFUDNOPQ $.
$}
