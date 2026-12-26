$( tests/elaborator/between-of-numbers-and-of-points/a-point-and-a-number-between, elaborated from tests/elaborator/between-of-numbers-and-of-points.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  $d A m $.
  $d B m $.
  $d C m $.
  $d D m $.
  $d E m $.
  tests.elaborator.between-of-numbers-and-of-points.a-point-and-a-number-between $p |- ( ( ( ( ( ( ( A e. CC /\ B e. CC ) /\ C e. CC ) /\ D e. RR ) /\ E e. RR ) /\ ( A =/= C /\ ( ( B - C ) / ( A - C ) ) e. RR /\ ( ( B - C ) / ( A - C ) ) < 0 ) ) /\ E. m e. RR ( ( ( D < m /\ m < E ) \/ ( E < m /\ m < D ) ) /\ 0 < m ) ) -> ( ( A =/= C /\ ( ( B - C ) / ( A - C ) ) e. RR /\ ( ( B - C ) / ( A - C ) ) < 0 ) /\ E. m e. RR ( ( ( D < m /\ m < E ) \/ ( E < m /\ m < D ) ) /\ 0 < m ) ) ) $=
    ( cc wcel wa cr wne cmin co cdiv cc0 clt wbr w3a cv wo wrex simpl simpr syl jca ) AGHZBGHZIZCGHZIZDJHZIZFJHZIZACKZBCLMZACLMZNMZJHZUROPQZRZIZDESZPQZVCFPQZIZFVCPQZVCDPQZIZTZOVCPQZIZEJUAZIZVAVMVNVBVAVBVMUBUNVAUCUDVBVMUCUE $.
$}
