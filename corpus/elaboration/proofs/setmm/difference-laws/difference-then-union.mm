$( proofs/setmm/difference-laws/difference-then-union, elaborated from proofs/setmm/difference-laws.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  proofs.setmm.difference-laws.difference-then-union $p |- ( ( A e. _V /\ B e. _V ) -> ( ( A \ B ) u. B ) = ( A u. B ) ) $=
    ( cvv wcel wa cdif cun wceq uncom a1i undif2 eqtrd ) ACDZBCDZEZABFZBGZBAGZABGZOQBPGZRQTHOPBIJTRHOBAKJLRSHOBAIJL $.
$}
