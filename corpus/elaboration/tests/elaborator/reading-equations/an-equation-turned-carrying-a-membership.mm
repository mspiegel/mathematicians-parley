$( tests/elaborator/reading-equations/an-equation-turned-carrying-a-membership, elaborated from tests/elaborator/reading-equations.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.elaborator.reading-equations.an-equation-turned-carrying-a-membership $p |- ( ( ( A e. CC /\ B e. RR ) /\ B = A ) -> A e. RR ) $=
    ( cc wcel cr wa wceq simpr eqcomd simpl syl eqeltrd ) ACDZBEDZFZBAGZFZABEQBAOPHIQONOPJMNHKL $.
$}
