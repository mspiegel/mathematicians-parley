$( tests/stdlib/divisibility/even-product, elaborated from tests/stdlib/divisibility.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.stdlib.divisibility.even-product $p |- ( ( ( A e. ZZ /\ 2 || A ) /\ B e. ZZ ) -> 2 || ( A x. B ) ) $=
    ( cz wcel c2 cdvds wbr wa cmul co simpl simpr syl w3a wi 2z a1i id 3jca dvdsmultr1 mpd ) ACDZEAFGZHZBCDZHZUCEABIJZFGZUFUDUCUDUEKZUBUCLMUFECDZUBUENUCUHOUFUJUBUEUJUFPQUFUDUBUIUDUBUBUBUCKUBRMMUDUELSEABTMUA $.
$}
