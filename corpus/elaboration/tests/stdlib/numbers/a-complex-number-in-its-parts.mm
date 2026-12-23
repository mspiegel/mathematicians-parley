$( tests/stdlib/numbers/a-complex-number-in-its-parts, elaborated from tests/stdlib/numbers.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  $d a b $.
  $d A a b $.
  tests.stdlib.numbers.a-complex-number-in-its-parts $p |- ( A e. CC -> E. a e. RR E. b e. RR A = ( a + ( _i x. b ) ) ) $=
    ( cc wcel cv ci cmul co caddc wceq cr wrex id cnre syl ) ADEZQABFGCFHIJIKCLMBLMQNBCAOP $.
$}
