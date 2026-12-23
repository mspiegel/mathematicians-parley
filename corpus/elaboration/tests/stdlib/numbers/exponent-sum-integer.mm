$( tests/stdlib/numbers/exponent-sum-integer, elaborated from tests/stdlib/numbers.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.stdlib.numbers.exponent-sum-integer $p |- ( ( ( ( A e. RR /\ -. A = 0 ) /\ B e. ZZ ) /\ C e. ZZ ) -> ( A ^ ( B + C ) ) = ( ( A ^ B ) x. ( A ^ C ) ) ) $=
    ( cr wcel cc0 wceq wn wa cz cc wne caddc co cexp cmul simpl id syl recn simpr wb df-ne a1i mpbird jca expaddz ) ADEZAFGZHZIZBJEZIZCJEZIZAKEZAFLZIZULUNIZIABCMNONABONACONPNGUOURUSUOUPUQUOUHUPUOUMUHUMUNQZUMUKUHUKULQZUKUHUHUHUJQUHRSSSATSUOUQUJUOUMUJUTUMUKUJVAUHUJUASSUQUJUBUOAFUCUDUEUFUOULUNUOUMULUTUKULUASUMUNUAUFUFABCUGS $.
$}
