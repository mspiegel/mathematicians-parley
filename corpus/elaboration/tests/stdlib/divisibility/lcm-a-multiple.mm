$( tests/stdlib/divisibility/lcm-a-multiple, elaborated from tests/stdlib/divisibility.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.stdlib.divisibility.lcm-a-multiple $p |- ( ( A e. ZZ /\ B e. ZZ ) -> A || ( A lcm B ) ) $=
    ( cz wcel wa clcm co cdvds wbr simpl id syl simpr jca dvdslcm simpld ) ACDZBCDZEZAABFGZHIZBTHIZSSUAUBESQRSQQQRJQKLQRMNABOLP $.
$}
