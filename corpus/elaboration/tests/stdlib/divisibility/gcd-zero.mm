$( tests/stdlib/divisibility/gcd-zero, elaborated from tests/stdlib/divisibility.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.stdlib.divisibility.gcd-zero $p |- ( A e. NN0 -> ( A gcd 0 ) = A ) $=
    ( cn0 wcel cc0 cgcd co wceq id nn0gcdid0 syl ) ABCZKADEFAGKHAIJ $.
$}
