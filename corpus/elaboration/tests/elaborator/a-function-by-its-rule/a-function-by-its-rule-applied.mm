$( tests/elaborator/a-function-by-its-rule/a-function-by-its-rule-applied, elaborated from tests/elaborator/a-function-by-its-rule.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/definitions.mm $]

${
  $d A x $.
  tests.elaborator.a-function-by-its-rule.a-function-by-its-rule-applied $p |- ( ( A e. RR /\ ( ( x e. RR |-> ( 2 x. x ) ) ` A ) = 4 ) -> ( 2 x. A ) = 4 ) $=
    ( cr wcel c2 cv cmul co cmpt cfv c4 wceq wa simpr cvv eqid id oveq2d simpl syl ovex a1i fvmptd3 eqeq1d mpbid ) BCDZBACEAFZGHZIZJZKLZMZUKEBGHZKLUFUKNULUJUMKULABUHUMCUIOUIPUGBLZUGBEGUNQRULUFUFUFUKSUFQTUMODULEBGUAUBUCUDUE $.
$}
