$( tests/elaborator/an-exhibit-at-an-identity-element/an-exhibit-at-an-identity-element, elaborated from tests/elaborator/an-exhibit-at-an-identity-element.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  $d A r $.
  $d B r $.
  $d C r $.
  tests.elaborator.an-exhibit-at-an-identity-element.an-exhibit-at-an-identity-element $p |- ( ( ( ( A e. CC /\ B e. CC ) /\ C e. CC ) /\ C = ( A + B ) ) -> E. r e. { 1 , 2 , 3 } C = ( A + ( r x. B ) ) ) $=
    ( cc wcel wa caddc co wceq c1 c2 c3 ctp cmul cv wrex cvv 1ex a1i tpid1g syl simpr simpl mullid eqcomd oveq2d eqeq2d mpbid jca id oveq1d rspcev ) AEFZBEFZGZCEFZGZCABHIZJZGZKKLMNZFZCAKBOIZHIZJZGCADPZBOIZHIZJZDVBQVAVCVFVAKRFZVCVKVASTKRLMUAUBVAUTVFURUTUCVAUSVECVABVDAHVAVDBVAUOVDBJVAURUOURUTUDURUPUOUPUQUDUNUOUCUBUBBUEUBUFUGUHUIUJVJVFDKVBVGKJZVIVECVLVHVDAHVLVGKBOVLUKULUGUHUMUB $.
$}
