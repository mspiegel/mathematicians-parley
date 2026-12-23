$( tests/stdlib/geometry/congruent-by-symbol, elaborated from tests/stdlib/geometry.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.stdlib.geometry.congruent-by-symbol $p |- ( ( ( ( ( ( ( ( ( A e. CC /\ B e. CC ) /\ C e. CC ) /\ D e. CC ) /\ E e. CC ) /\ F e. CC ) /\ ( ( ( ( ( ( abs ` ( A - B ) ) = ( abs ` ( D - E ) ) /\ ( abs ` ( B - C ) ) = ( abs ` ( E - F ) ) ) /\ ( abs ` ( C - A ) ) = ( abs ` ( F - D ) ) ) /\ ( abs ` ( ( A - B ) ang ( C - B ) ) ) = ( abs ` ( ( D - E ) ang ( F - E ) ) ) ) /\ ( abs ` ( ( B - C ) ang ( A - C ) ) ) = ( abs ` ( ( E - F ) ang ( D - F ) ) ) ) /\ ( abs ` ( ( C - A ) ang ( B - A ) ) ) = ( abs ` ( ( F - D ) ang ( E - D ) ) ) ) ) /\ ( ( ( -. A = B /\ -. B = C ) /\ -. A = C ) /\ -. ( ( C - A ) / ( B - A ) ) e. RR ) ) /\ ( ( ( -. D = E /\ -. E = F ) /\ -. D = F ) /\ -. ( ( F - D ) / ( E - D ) ) e. RR ) ) -> ( abs ` ( A - B ) ) = ( abs ` ( D - E ) ) ) $=
    ( cc wcel wa cmin co cabs cfv wceq cang wn cdiv cr simpl simpr syl wb biid a1i mpbid simpld ) AGHZBGHZIZCGHZIZDGHZIZEGHZIZFGHZIZABJKZLMZDEJKZLMZNZBCJKZLMZEFJKZLMZNZIZCAJKZLMZFDJKZLMZNZIZURCBJKZOKZLMZUTFEJKZOKZLMZNZIZVCACJKZOKZLMZVEDFJKZOKZLMZNZIZVIBAJKZOKZLMZVKEDJKZOKZLMZNZIZIZABNZPZBCNZPZIZACNZPZIZVIWKQKZRHZPZIZIZDENZPZEFNZPZIZDFNZPZIZVKWNQKZRHZPZIZIZVBVGYEVHVMYEVNWAYEWBWIYEWJWQYEWRWRYEXLWRXLYDSXLWSWRWSXKSUQWRTUAUAWRWRUBYEWRUCUDUEUFUFUFUFUF $.
$}
