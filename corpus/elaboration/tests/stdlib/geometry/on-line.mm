$( tests/stdlib/geometry/on-line, elaborated from tests/stdlib/geometry.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.stdlib.geometry.on-line $p |- ( ( ( ( ( A e. CC /\ B e. CC ) /\ C e. CC ) /\ ( B = C \/ ( ( A - B ) / ( C - B ) ) e. RR ) ) /\ -. B = C ) -> ( B = C \/ ( ( A - B ) / ( C - B ) ) e. RR ) ) $=
    ( cc wcel wa wceq cmin co cdiv cr wo wn simpl simpr syl wb biid a1i mpbid ) ADEZBDEZFZCDEZFZBCGZABHIZCBHIZJIZKEZLZFZUFMZFZUKUKUNULUKULUMNUEUKOPUKUKQUNUKRST $.
$}
