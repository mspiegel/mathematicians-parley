$( tests/stdlib/sums/range-empty, elaborated from tests/stdlib/sums.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.stdlib.sums.range-empty $p |- ( 1 ... 0 ) = (/) $=
    ( c1 cc0 cfz co c0 wceq wtru fz10 a1i mptru ) ABCDZEFZLGHIJ $.
$}
