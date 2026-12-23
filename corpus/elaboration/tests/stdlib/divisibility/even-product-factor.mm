$( tests/stdlib/divisibility/even-product-factor, elaborated from tests/stdlib/divisibility.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.stdlib.divisibility.even-product-factor $p |- ( ( A e. ZZ /\ B e. ZZ ) -> ( 2 || ( A x. B ) <-> ( 2 || A \/ 2 || B ) ) ) $=
    ( cz wcel wa c2 cprime w3a cmul co cdvds wbr wo wb 2prm a1i simpl id syl simpr 3jca euclemma ) ACDZBCDZEZFGDZUCUDHFABIJKLFAKLFBKLMNUEUFUCUDUFUEOPUEUCUCUCUDQUCRSUCUDTUAFABUBS $.
$}
