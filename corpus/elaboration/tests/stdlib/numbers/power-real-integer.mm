$( tests/stdlib/numbers/power-real-integer, elaborated from tests/stdlib/numbers.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.stdlib.numbers.power-real-integer $p |- ( ( ( A e. RR /\ -. A = 0 ) /\ B e. ZZ ) -> ( A ^ ( B - 1 ) ) e. RR ) $=
    ( cr wcel cc0 wceq wn wa cz wne c1 cmin co w3a cexp simpl id syl simpr wb df-ne a1i mpbird 1z zsubcld 3jca reexpclz ) ACDZAEFZGZHZBIDZHZUHAEJZBKLMZIDZNAUOOMCDUMUHUNUPUMUKUHUKULPZUKUHUHUHUJPUHQRRUMUNUJUMUKUJUQUHUJSRUNUJTUMAEUAUBUCUMBKUKULSKIDUMUDUBUEUFAUOUGR $.
$}
