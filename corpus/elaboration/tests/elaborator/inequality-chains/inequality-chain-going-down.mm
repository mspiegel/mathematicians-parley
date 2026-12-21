$( tests/elaborator/inequality-chains/inequality-chain-going-down, elaborated from tests/elaborator/inequality-chains.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/definitions.mm $]

${
  tests.elaborator.inequality-chains.inequality-chain-going-down $p |- ( ( A e. RR /\ ( -. A = 0 /\ ( A < 2 /\ 1 <_ A ) ) ) -> ( ( -. A = 0 /\ A < 2 ) /\ 1 <_ A ) ) $=
    ( cr wcel cc0 wceq wn c2 clt wbr c1 cle wa simpr simpld simprd jca ) ABCZADEZFZAGHIZJAKIZLZLZLZSTLUAUDSTUDSUBQUCMZNUDTUAUDSUBUEOZNPUDTUAUFOP $.
$}
