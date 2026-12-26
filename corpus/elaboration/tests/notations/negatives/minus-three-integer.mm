$( tests/notations/negatives/minus-three-integer, elaborated from tests/notations/negatives.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.notations.negatives.minus-three-integer $p |- -u 3 e. ZZ $=
    ( c3 cneg cz wcel wtru 3z a1i znegcld mptru ) ABCDEAACDEFGHI $.
$}
