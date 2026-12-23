$( tests/stdlib/divisibility/an-odd-number-is-an-integer-two-does-not-divide, elaborated from tests/stdlib/divisibility.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.stdlib.divisibility.an-odd-number-is-an-integer-two-does-not-divide $p |- ( ( A e. ZZ /\ ( A e. ZZ /\ -. 2 || A ) ) -> ( A e. ZZ /\ -. 2 || A ) ) $=
    ( cz wcel c2 cdvds wbr wn wa simpr wb biid a1i mpbid ) ABCZNDAEFZGZHZHZQQNQIQQJRQKLM $.
$}
