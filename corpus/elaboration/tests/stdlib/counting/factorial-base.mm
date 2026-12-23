$( tests/stdlib/counting/factorial-base, elaborated from tests/stdlib/counting.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.stdlib.counting.factorial-base $p |- ( ! ` 1 ) = 1 $=
    ( c1 cfa cfv wceq wtru fac1 a1i mptru ) ABCZADZJEFGH $.
$}
