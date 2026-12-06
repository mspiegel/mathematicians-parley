$( tests/elaborator/a-fact-restated-in-its-other-form/a-member-of-a-power-set-restated, elaborated from tests/elaborator/a-fact-restated-in-its-other-form.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/proved.mm $]

${
  tests.elaborator.a-fact-restated-in-its-other-form.a-member-of-a-power-set-restated $p |- ( ( ( A e. _V /\ B e. _V ) /\ B C_ A ) -> B e. ~P A ) $=
    ( cvv wcel wa wss cpw simpl id syl simpr jca gsspw ) ACDZBCDZEZBAFZEZNQEBAGDRNQRPNPQHPNNNOHNIJJPQKLBACMJ $.
$}
