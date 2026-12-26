$( tests/stdlib/logarithms/exp-sum, elaborated from tests/stdlib/logarithms.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.stdlib.logarithms.exp-sum $p |- ( ( A e. CC /\ B e. CC ) -> ( exp ` ( A + B ) ) = ( ( exp ` A ) x. ( exp ` B ) ) ) $=
    ( cc wcel wa caddc co ce cfv cmul wceq simpl id syl simpr jca efadd ) ACDZBCDZEZTABFGHIAHIBHIJGKTRSTRRRSLRMNRSOPABQN $.
$}
