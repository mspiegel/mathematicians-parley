$( tests/stdlib/divisibility/zero-divides, elaborated from tests/stdlib/divisibility.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.stdlib.divisibility.zero-divides $p |- ( A e. ZZ -> ( 0 || A <-> A = 0 ) ) $=
    ( cz wcel cc0 cdvds wbr wceq wb id 0dvds syl ) ABCZLDAEFADGHLIAJK $.
$}
