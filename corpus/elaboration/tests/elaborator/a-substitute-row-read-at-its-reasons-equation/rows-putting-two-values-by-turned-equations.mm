$( tests/elaborator/a-substitute-row-read-at-its-reasons-equation/rows-putting-two-values-by-turned-equations, elaborated from tests/elaborator/a-substitute-row-read-at-its-reasons-equation.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/definitions.mm $]

${
  tests.elaborator.a-substitute-row-read-at-its-reasons-equation.rows-putting-two-values-by-turned-equations $p |- ( ( ( ( ( ( ( ( ( A e. ~P RR /\ B : A --> RR ) /\ C : A --> RR ) /\ D e. A ) /\ E e. A ) /\ F e. RR ) /\ ( C ` D ) = ( B ` D ) ) /\ ( C ` E ) = ( B ` E ) ) /\ ( abs ` ( ( B ` D ) - ( B ` E ) ) ) < F ) -> ( abs ` ( ( C ` D ) - ( C ` E ) ) ) < F ) $=
    ( cr cpw wcel wf wa cfv wceq cmin co cabs clt wbr simpr simpl syl eqcomd oveq1d fveq2d breq1d mpbid oveq2d ) AGHZIZAGBJZKZAGCJZKZDAIZKZEAIZKZFGIZKZDCLZDBLZMZKZECLZEBLZMZKZVAVENOZPLZFQRZKZUTVENOZPLZFQRZUTVDNOZPLZFQRVKVJVNVGVJSVKVIVMFQVKVHVLPVKVAUTVENVKUTVAVKVGVBVGVJTZVGVCVBVCVFTUSVBSUAUAUBUCUDUEUFVKVMVPFQVKVLVOPVKVEVDUTNVKVDVEVKVGVFVQVCVFSUAUBUGUDUEUF $.
$}
