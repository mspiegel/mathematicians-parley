$( tests/elaborator/a-value-with-a-comma/a-value-with-a-comma-last, elaborated from tests/elaborator/a-value-with-a-comma.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.elaborator.a-value-with-a-comma.a-value-with-a-comma-last $p |- ( ( ( ( ( ( A e. CC /\ B e. CC ) /\ C e. CC ) /\ D e. RR ) /\ ( D = 1 <-> ( A = B \/ ( ( C - A ) / ( B - A ) ) e. RR ) ) ) /\ -. ( A = B \/ ( ( C - A ) / ( B - A ) ) e. RR ) ) -> -. D = 1 ) $=
    ( cc wcel wa cr c1 wceq cmin co cdiv wo wb wn simpr simpl syl mtbird ) AEFZBEFZGZCEFZGZDHFZGZDIJZABJZCAKLZBAKLZMLZHFZNZOZGZUNPZGZUHUNUPUQQURUPUOUPUQRUGUOQST $.
$}
