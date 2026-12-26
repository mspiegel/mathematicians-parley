$( tests/stdlib/trigonometry/sin-cos-squares, elaborated from tests/stdlib/trigonometry.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.stdlib.trigonometry.sin-cos-squares $p |- ( A e. CC -> ( ( ( sin ` A ) ^ 2 ) + ( ( cos ` A ) ^ 2 ) ) = 1 ) $=
    ( cc wcel csin cfv c2 cexp co ccos caddc c1 wceq id sincossq syl ) ABCZPADEFGHAIEFGHJHKLPMANO $.
$}
