$( tests/elaborator/a-value-put-into-a-line-turned/a-value-put-into-a-line-claimed-turned-round, elaborated from tests/elaborator/a-value-put-into-a-line-turned.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.elaborator.a-value-put-into-a-line-turned.a-value-put-into-a-line-claimed-turned-round $p |- ( ( ( ( ( A e. ZZ /\ B e. ZZ ) /\ C e. RR ) /\ B = A ) /\ B = ( C / 2 ) ) -> A = ( C / 2 ) ) $=
    ( cz wcel wa cr wceq c2 cdiv co simpl simpr syl eqeq1d mpbid eqcomd ) ADEZBDEZFZCGEZFZBAHZFZBCIJKZHZFZUEAUGUCUEAHUGUDUCUDUFLUBUCMNUGBUEAUDUFMOPQ $.
$}
