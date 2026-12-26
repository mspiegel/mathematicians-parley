$( tests/elaborator/a-map-written-short/a-map-written-short-read-at-a-value, elaborated from tests/elaborator/a-map-written-short.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  $d A y $.
  tests.elaborator.a-map-written-short.a-map-written-short-read-at-a-value $p |- ( ( A e. RR /\ ( ( y e. RR |-> ( y + 1 ) ) ` A ) = 3 ) -> ( A + 1 ) = 3 ) $=
    ( cr wcel cv c1 caddc co cmpt cfv c3 wceq wa simpr cvv eqid id oveq1d simpl syl ovex a1i fvmptd3 eqeq1d mpbid ) BCDZBACAEZFGHZIZJZKLZMZUKBFGHZKLUFUKNULUJUMKULABUHUMCUIOUIPUGBLZUGBFGUNQRULUFUFUFUKSUFQTUMODULBFGUAUBUCUDUE $.
$}
