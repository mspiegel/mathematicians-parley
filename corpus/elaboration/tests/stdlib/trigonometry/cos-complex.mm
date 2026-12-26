$( tests/stdlib/trigonometry/cos-complex, elaborated from tests/stdlib/trigonometry.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.stdlib.trigonometry.cos-complex $p |- ( A e. CC -> ( cos ` A ) e. CC ) $=
    ( cc wcel ccos cfv id coscl syl ) ABCZIADEBCIFAGH $.
$}
