$( tests/elaborator/a-substitute-row-read-at-its-reasons-equation/a-row-putting-a-value-by-a-hypothesis, elaborated from tests/elaborator/a-substitute-row-read-at-its-reasons-equation.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/definitions.mm $]

${
  tests.elaborator.a-substitute-row-read-at-its-reasons-equation.a-row-putting-a-value-by-a-hypothesis $p |- ( ( ( ( ( ( ( A e. ~P RR /\ B : A --> RR ) /\ C : A --> RR ) /\ D e. A ) /\ E e. RR ) /\ ( B ` D ) = ( C ` D ) ) /\ ( abs ` ( ( B ` D ) - E ) ) < 1 ) -> ( abs ` ( ( C ` D ) - E ) ) < 1 ) $=
    ( cr cpw wcel wf wa cfv wceq cmin co cabs c1 clt wbr simpr simpl syl oveq1d fveq2d breq1d mpbid ) AFGZHZAFBIZJZAFCIZJZDAHZJZEFHZJZDBKZDCKZLZJZUPEMNZOKZPQRZJZVBUQEMNZOKZPQRUSVBSVCVAVEPQVCUTVDOVCUPUQEMVCUSURUSVBTUOURSUAUBUCUDUE $.
$}
