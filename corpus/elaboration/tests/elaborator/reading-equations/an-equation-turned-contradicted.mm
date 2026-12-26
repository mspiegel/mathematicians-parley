$( tests/elaborator/reading-equations/an-equation-turned-contradicted, elaborated from tests/elaborator/reading-equations.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.elaborator.reading-equations.an-equation-turned-contradicted $p |- ( ( ( A e. RR /\ B e. RR ) /\ B = A ) -> A = B ) $=
    ( cr wcel wa wceq wn simpl simpr syl eqcomd pm2.21dd ex pm2.18d ) ACDZBCDZEZBAFZEZABFZSTGZTSUAEZTTUBBAUBSRSUAHQRIJKSUAILMN $.
$}
