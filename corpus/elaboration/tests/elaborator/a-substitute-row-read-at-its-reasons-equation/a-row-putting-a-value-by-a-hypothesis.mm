$( tests/elaborator/a-substitute-row-read-at-its-reasons-equation/a-row-putting-a-value-by-a-hypothesis, elaborated from tests/elaborator/a-substitute-row-read-at-its-reasons-equation.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.elaborator.a-substitute-row-read-at-its-reasons-equation.a-row-putting-a-value-by-a-hypothesis $p |- ( ( ( ( ( ( ( A e. ~P RR /\ B : A --> RR ) /\ C : A --> RR ) /\ D e. A ) /\ E e. RR ) /\ ( B ` D ) = ( C ` D ) ) /\ ( abs ` ( ( B ` D ) - E ) ) < 1 ) -> ( abs ` ( ( C ` D ) - E ) ) < 1 ) $=
    ( cr cpw wcel wf wa cfv wceq cmin co cabs c1 clt wbr simpr simpl syl oveq1d fveq2d breq1d mpbid ) AFGZHZAFBIZJZAFCIZJZDAHZJZEFHZJZDBKZDCKZLZJZUPEMNZOKZPQRZJZVBUQEMNZOKZPQRUSVBSVCVAVEPQVCUTVDOVCUPUQEMVCUSURUSVBTUOURSUAUBUCUDUE $.
$}
