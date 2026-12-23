$( tests/stdlib/geometry/equilateral, elaborated from tests/stdlib/geometry.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.stdlib.geometry.equilateral $p |- ( ( ( ( ( ( A e. CC /\ B e. CC ) /\ C e. CC ) /\ ( ( ( -. A = B /\ -. B = C ) /\ -. A = C ) /\ -. ( ( C - A ) / ( B - A ) ) e. RR ) ) /\ ( abs ` ( A - B ) ) = ( abs ` ( B - C ) ) ) /\ ( abs ` ( B - C ) ) = ( abs ` ( C - A ) ) ) -> ( ( ( ( ( -. A = B /\ -. B = C ) /\ -. A = C ) /\ -. ( ( C - A ) / ( B - A ) ) e. RR ) /\ ( abs ` ( A - B ) ) = ( abs ` ( B - C ) ) ) /\ ( abs ` ( B - C ) ) = ( abs ` ( C - A ) ) ) ) $=
    ( cc wcel wa wceq wn cmin co cdiv cr cabs cfv simpl simpr syl jca wb biid a1i mpbird ) ADEZBDEZFZCDEZFZABGZHZBCGZHZFZACGZHZFZCAIJZBAIJZKJZLEZHZFZFZABIJZMNZBCIJZMNZGZFZVFUPMNZGZFZVAVGFZVJFZVMVKVLVJVKVAVGVKVHVAVHVJOZVHVBVAVBVGOUGVAPQQVKVHVGVNVBVGPQRVHVJPRVMVMSVKVMTUAUB $.
$}
