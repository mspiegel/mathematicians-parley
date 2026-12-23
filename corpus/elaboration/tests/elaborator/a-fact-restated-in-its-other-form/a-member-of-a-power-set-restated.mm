$( tests/elaborator/a-fact-restated-in-its-other-form/a-member-of-a-power-set-restated, elaborated from tests/elaborator/a-fact-restated-in-its-other-form.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/proved.mm $]

${
  tests.elaborator.a-fact-restated-in-its-other-form.a-member-of-a-power-set-restated $p |- ( ( ( A e. _V /\ B e. _V ) /\ B C_ A ) -> B e. ~P A ) $=
    ( cvv wcel wa wss cpw simpl id syl simpr jca gsspw ) ACDZBCDZEZBAFZEZNQEBAGDRNQRPNPQHPNNNOHNIJJPQKLBACMJ $.
$}
