$( tests/stdlib/numbers/abs-nonneg, elaborated from tests/stdlib/numbers.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.stdlib.numbers.abs-nonneg $p |- ( A e. RR -> 0 <_ ( abs ` A ) ) $=
    ( cr wcel cc cc0 cabs cfv cle wbr id recn syl absge0 ) ABCZADCZEAFGHINNONJAKLAML $.
$}
