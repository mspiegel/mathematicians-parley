$( tests/elaborator/inequality-chains/inequality-chain-going-down, elaborated from tests/elaborator/inequality-chains.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.elaborator.inequality-chains.inequality-chain-going-down $p |- ( ( A e. RR /\ ( -. A = 0 /\ ( A < 2 /\ 1 <_ A ) ) ) -> ( ( -. A = 0 /\ A < 2 ) /\ 1 <_ A ) ) $=
    ( cr wcel cc0 wceq wn c2 clt wbr c1 cle wa simpr simpld simprd jca ) ABCZADEZFZAGHIZJAKIZLZLZLZSTLUAUDSTUDSUBQUCMZNUDTUAUDSUBUEOZNPUDTUAUFOP $.
$}
