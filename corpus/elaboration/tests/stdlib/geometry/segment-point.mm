$( tests/stdlib/geometry/segment-point, elaborated from tests/stdlib/geometry.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/proved.mm $]

${
  $d A m $.
  $d B m $.
  $d C m $.
  tests.stdlib.geometry.segment-point $p |- ( ( ( ( ( A e. CC /\ B e. CC ) /\ C e. RR ) /\ 0 < C ) /\ C < ( abs ` ( A - B ) ) ) -> E. m e. CC ( ( A =/= m /\ ( ( B - m ) / ( A - m ) ) e. RR /\ ( ( B - m ) / ( A - m ) ) < 0 ) /\ ( abs ` ( A - m ) ) = C ) ) $=
    ( cc wcel wa cr cc0 clt wbr cmin co cabs cfv cv wne cdiv w3a wceq wrex simpl id syl simpr jca gsegpt ) AEFZBEFZGZCHFZGZICJKZGZCABLMZNOZJKZGZURADPZQBUSLMZAUSLMZRMZHFVBIJKSVANOCTGDEUAURUNUQURULUMURUJUKURUHUIURUNUHUNUQUBZUNULUHULUMUBZULUJUHUJUKUBZUJUHUHUHUIUBUHUCUDUDUDUDURUNUIVCUNULUIVDULUJUIVEUHUIUEUDUDUDUFURUNUKVCUNULUKVDUJUKUEUDUDUFURUNUMVCULUMUEUDUFUNUQUEUFDABCUGUD $.
$}
