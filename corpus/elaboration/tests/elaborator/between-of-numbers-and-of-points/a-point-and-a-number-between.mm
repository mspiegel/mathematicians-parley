$( tests/elaborator/between-of-numbers-and-of-points/a-point-and-a-number-between, elaborated from tests/elaborator/between-of-numbers-and-of-points.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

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
