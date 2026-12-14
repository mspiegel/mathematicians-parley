$( tests/stdlib/numbers/a-conjugate-of-parts, elaborated from tests/stdlib/numbers.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/definitions.mm $]

${
  tests.stdlib.numbers.a-conjugate-of-parts $p |- ( ( A e. RR /\ B e. RR ) -> ( * ` ( A + ( _i x. B ) ) ) = ( A - ( _i x. B ) ) ) $=
    ( cr wcel wa ci cmul co caddc ccj cfv cmin wceq simpl id syl simpr jca cjreim ) ACDZBCDZEZUBAFBGHZIHJKAUCLHMUBTUAUBTTTUANTOPTUAQRABSP $.
$}
