$( tests/elaborator/an-assume-line-of-several-sentences/an-opening-assume-of-several-sentences, elaborated from tests/elaborator/an-assume-line-of-several-sentences.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.elaborator.an-assume-line-of-several-sentences.an-opening-assume-of-several-sentences $p |- ( ( A e. RR /\ B e. RR ) -> ( ( A = 1 /\ B = 2 ) -> ( A + B ) = 3 ) ) $=
    ( cr wcel wa c1 wceq c2 caddc co c3 simpr simpl syl oveq1d oveq2d eqtrd eqid oveq12i 1p2e3 eqtri eqtr4i a1i ex ) ACDZBCDZEZAFGZBHGZEZABIJZKGUGUJEZUKFHIJZKULUKFBIJUMULAFBIULUJUHUGUJLZUHUIMNOULBHFIULUJUIUNUHUILNPQUMKGULUMKKUMUMKFFHHIFRHRSTUAKRUBUCQUD $.
$}
