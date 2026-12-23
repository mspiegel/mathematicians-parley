$( tests/elaborator/a-map-applied-at-a-point/a-map-applied-at-a-point, elaborated from tests/elaborator/a-map-applied-at-a-point.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  $d A x $.
  $d B x $.
  tests.elaborator.a-map-applied-at-a-point.a-map-applied-at-a-point $p |- ( ( ( A : RR --> RR /\ B : RR --> RR ) /\ B = ( x e. RR |-> ( A ` ( x + 1 ) ) ) ) -> ( B ` 0 ) = ( A ` ( 0 + 1 ) ) ) $=
    ( cr wf wa cv c1 caddc co cfv cmpt wceq cc0 simpr fveq1d cvv eqid id oveq1d fveq2d wcel 0re a1i fvex fvmptd3 eqeq2d mpbid ) DDBEZDDCEZFZCADAGZHIJZBKZLZMZFZNCKZNUOKZMURNHIJZBKZMUQNCUOUKUPOPUQUSVAURUQANUNVADUOQUORULNMZUMUTBVBULNHIVBSTUANDUBUQUCUDVAQUBUQUTBUEUDUFUGUH $.
$}
