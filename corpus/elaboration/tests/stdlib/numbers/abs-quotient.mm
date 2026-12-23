$( tests/stdlib/numbers/abs-quotient, elaborated from tests/stdlib/numbers.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.stdlib.numbers.abs-quotient $p |- ( ( ( A e. RR /\ B e. RR ) /\ -. B = 0 ) -> ( abs ` ( A / B ) ) = ( ( abs ` A ) / ( abs ` B ) ) ) $=
    ( cr wcel wa cc0 wceq wn cc wne w3a cdiv co cabs cfv simpl id syl recn simpr wb df-ne a1i mpbird 3jca absdiv ) ACDZBCDZEZBFGZHZEZAIDZBIDZBFJZKABLMNOANOBNOLMGULUMUNUOULUGUMULUIUGUIUKPZUIUGUGUGUHPUGQRRASRULUHUNULUIUHUPUGUHTRBSRULUOUKUIUKTUOUKUAULBFUBUCUDUEABUFR $.
$}
