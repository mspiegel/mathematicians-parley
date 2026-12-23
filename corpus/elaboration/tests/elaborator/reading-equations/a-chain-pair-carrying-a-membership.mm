$( tests/elaborator/reading-equations/a-chain-pair-carrying-a-membership, elaborated from tests/elaborator/reading-equations.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.elaborator.reading-equations.a-chain-pair-carrying-a-membership $p |- ( ( ( ( A e. CC /\ B e. CC ) /\ C e. RR ) /\ ( A = B /\ B = C ) ) -> A e. RR ) $=
    ( cc wcel wa cr wceq simpr simpl syl eqeltrd ) ADEZBDEZFZCGEZFZABHZBCHZFZFZABGUATRQTIZRSJKUABCGUATSUBRSIKUAQPQTJOPIKLL $.
$}
