$( tests/stdlib/numbers/nat0-nonzero, elaborated from tests/stdlib/numbers.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.stdlib.numbers.nat0-nonzero $p |- ( ( A e. NN0 /\ -. A = 0 ) -> A e. NN ) $=
    ( cn0 wcel cc0 wceq wn wa wne cn simpl id syl simpr wb df-ne a1i mpbird jca elnnne0 sylibr ) ABCZADEZFZGZUAADHZGAICUDUAUEUDUAUAUAUCJUAKLUDUEUCUAUCMUEUCNUDADOPQRAST $.
$}
