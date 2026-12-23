$( tests/stdlib/logarithms/exp-real, elaborated from tests/stdlib/logarithms.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.stdlib.logarithms.exp-real $p |- ( A e. RR -> ( exp ` A ) e. RR ) $=
    ( cr wcel ce cfv id reefcl syl ) ABCZIADEBCIFAGH $.
$}
