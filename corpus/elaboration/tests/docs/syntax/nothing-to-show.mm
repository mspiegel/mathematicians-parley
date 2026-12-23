$( tests/docs/syntax/nothing-to-show, elaborated from tests/docs/syntax.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  $d k m x $.
  $d A k m x $.
  $d B k m x $.
  $d C k m x $.
  tests.docs.syntax.nothing-to-show $p |- ( ( ( A e. NN0 /\ B e. _V ) /\ C : NN0 --> B ) -> A. x e. B ( ( ( 0 <_ A /\ x = ( C ` 0 ) ) /\ -. x = ( C ` 0 ) ) -> x = ( C ` A ) ) ) $=
    ( cn0 wcel cvv wa wf cc0 cle wbr vm cv cfv wceq wn wi wral simpr simpld simprd pm2.21dd ex ralrimiva wb vk id eqeq1d anbi2d notbid anbi12d imbi12d cbvralvw bitr4i a1i mpbid ) BEFZCGFZHZECDIZHZJBKLZMNZJDOZPZHZVFQZHZVDBDOZPZRZMCSZVCANZVEPZHZVOQZHZVNVJPZRZACSZVBVLMCVBVDCFZHZVIVKWCVIHZVFVKWDVCVFWDVGVHWCVITZUAUBWDVGVHWEUBUCUDUEVMWAUFVBVMVCUGNZVEPZHZWGQZHZWFVJPZRZUGCSWAVLWLMUGCVDWFPZVIWJVKWKWMVGWHVHWIWMVFWGVCWMVDWFVEWMUHZUIZUJWMVFWGWOUKULWMVDWFVJWNUIUMUNVTWLAUGCVNWFPZVRWJVSWKWPVPWHVQWIWPVOWGVCWPVNWFVEWPUHZUIZUJWPVOWGWRUKULWPVNWFVJWQUIUMUNUOUPUQ $.
$}
