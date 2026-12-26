$( tests/stdlib/divisibility/an-even-number-is-divisible-by-two, elaborated from tests/stdlib/divisibility.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.stdlib.divisibility.an-even-number-is-divisible-by-two $p |- ( ( A e. ZZ /\ 2 || A ) -> 2 || A ) $=
    ( cz wcel c2 cdvds wbr wa simpr wb biid a1i mpbid ) ABCZDAEFZGZNNMNHNNIONJKL $.
$}
