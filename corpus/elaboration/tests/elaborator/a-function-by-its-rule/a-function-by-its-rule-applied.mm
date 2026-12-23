$( tests/elaborator/a-function-by-its-rule/a-function-by-its-rule-applied, elaborated from tests/elaborator/a-function-by-its-rule.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  $d A x $.
  tests.elaborator.a-function-by-its-rule.a-function-by-its-rule-applied $p |- ( ( A e. RR /\ ( ( x e. RR |-> ( 2 x. x ) ) ` A ) = 4 ) -> ( 2 x. A ) = 4 ) $=
    ( cr wcel c2 cv cmul co cmpt cfv c4 wceq wa simpr cvv eqid id oveq2d simpl syl ovex a1i fvmptd3 eqeq1d mpbid ) BCDZBACEAFZGHZIZJZKLZMZUKEBGHZKLUFUKNULUJUMKULABUHUMCUIOUIPUGBLZUGBEGUNQRULUFUFUFUKSUFQTUMODULEBGUAUBUCUDUE $.
$}
