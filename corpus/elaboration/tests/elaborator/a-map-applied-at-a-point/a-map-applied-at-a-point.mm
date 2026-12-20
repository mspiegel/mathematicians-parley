$( tests/elaborator/a-map-applied-at-a-point/a-map-applied-at-a-point, elaborated from tests/elaborator/a-map-applied-at-a-point.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/definitions.mm $]

${
  $d A x $.
  $d B x $.
  tests.elaborator.a-map-applied-at-a-point.a-map-applied-at-a-point $p |- ( ( ( A : RR --> RR /\ B : RR --> RR ) /\ B = ( x e. RR |-> ( A ` ( x + 1 ) ) ) ) -> ( B ` 0 ) = ( A ` ( 0 + 1 ) ) ) $=
    ( cr wf wa cv c1 caddc co cfv cmpt wceq cc0 simpr fveq1d cvv eqid id oveq1d fveq2d wcel 0re a1i fvex fvmptd3 eqeq2d mpbid ) DDBEZDDCEZFZCADAGZHIJZBKZLZMZFZNCKZNUOKZMURNHIJZBKZMUQNCUOUKUPOPUQUSVAURUQANUNVADUOQUORULNMZUMUTBVBULNHIVBSTUANDUBUQUCUDVAQUBUQUTBUEUDUFUGUH $.
$}
