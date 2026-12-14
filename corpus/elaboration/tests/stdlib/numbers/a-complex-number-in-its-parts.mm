$( tests/stdlib/numbers/a-complex-number-in-its-parts, elaborated from tests/stdlib/numbers.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/definitions.mm $]

${
  $d a b $.
  $d A a b $.
  tests.stdlib.numbers.a-complex-number-in-its-parts $p |- ( A e. CC -> E. a e. RR E. b e. RR A = ( a + ( _i x. b ) ) ) $=
    ( cc wcel cv ci cmul co caddc wceq cr wrex id cnre syl ) ADEZQABFGCFHIJIKCLMBLMQNBCAOP $.
$}
