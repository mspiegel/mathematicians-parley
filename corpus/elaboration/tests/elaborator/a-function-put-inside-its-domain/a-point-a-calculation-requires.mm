$( tests/elaborator/a-function-put-inside-its-domain/a-point-a-calculation-requires, elaborated from tests/elaborator/a-function-put-inside-its-domain.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.elaborator.a-function-put-inside-its-domain.a-point-a-calculation-requires $p |- ( ( ( ( ( ( ( A e. _V /\ B e. _V ) /\ C : B --> A ) /\ D : A --> RR ) /\ E : A --> RR ) /\ D = E ) /\ F e. B ) -> ( D ` ( C ` F ) ) = ( E ` ( C ` F ) ) ) $=
    ( cvv wcel wa wf cr wceq cfv simpl simpr syl jca ffvelcdm fveq1d simprd ) AGHZBGHZIZBACJZIZAKDJZIZAKEJZIZDELZIZFBHZIZFCMZAHZUNDMZUNEMZLZUMUOURUMUDULIUOUMUDULUMUKUDUKULNZUKUIUDUIUJNUIUGUDUGUHNUGUEUDUEUFNUCUDOPPPPUKULOQBAFCRPUMUNDEUMUKUJUSUIUJOPSQT $.
$}
