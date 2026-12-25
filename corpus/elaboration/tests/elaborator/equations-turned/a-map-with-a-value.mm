$( tests/elaborator/equations-turned/a-map-with-a-value, elaborated from tests/elaborator/equations-turned.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.elaborator.equations-turned.a-map-with-a-value $p |- ( ( ( ( A e. _V /\ B e. A ) /\ C : A --> A ) /\ ( C ` B ) = B ) -> ( C : A --> A /\ ( C ` B ) = B ) ) $=
    ( cvv wcel wa wf cfv wceq simpl simpr syl jca ) ADEZBAEZFZAACGZFZBCHZBIZFZQTUARQRTJPQKLRTKM $.
$}
