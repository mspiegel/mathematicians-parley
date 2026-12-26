$( tests/elaborator/a-substitute-row-read-at-its-reasons-equation/rows-putting-two-values-by-turned-equations, elaborated from tests/elaborator/a-substitute-row-read-at-its-reasons-equation.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.elaborator.a-substitute-row-read-at-its-reasons-equation.rows-putting-two-values-by-turned-equations $p |- ( ( ( ( ( ( ( ( ( A e. ~P RR /\ B : A --> RR ) /\ C : A --> RR ) /\ D e. A ) /\ E e. A ) /\ F e. RR ) /\ ( C ` D ) = ( B ` D ) ) /\ ( C ` E ) = ( B ` E ) ) /\ ( abs ` ( ( B ` D ) - ( B ` E ) ) ) < F ) -> ( abs ` ( ( C ` D ) - ( C ` E ) ) ) < F ) $=
    ( cr cpw wcel wf wa cfv wceq cmin co cabs clt wbr simpr simpl syl eqcomd oveq1d fveq2d breq1d mpbid oveq2d ) AGHZIZAGBJZKZAGCJZKZDAIZKZEAIZKZFGIZKZDCLZDBLZMZKZECLZEBLZMZKZVAVENOZPLZFQRZKZUTVENOZPLZFQRZUTVDNOZPLZFQRVKVJVNVGVJSVKVIVMFQVKVHVLPVKVAUTVENVKUTVAVKVGVBVGVJTZVGVCVBVCVFTUSVBSUAUAUBUCUDUEUFVKVMVPFQVKVLVOPVKVEVDUTNVKVDVEVKVGVFVQVCVFSUAUBUGUDUEUF $.
$}
