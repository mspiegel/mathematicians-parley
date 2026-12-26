$( tests/elaborator/identity-elements/substitute-row/dropped, elaborated from tests/elaborator/identity-elements/substitute-row.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.elaborator.identity-elements.substitute-row.dropped $p |- ( ( ( ( A e. RR /\ B e. RR ) /\ B = 3 ) /\ ( A + 0 ) < B ) -> A < 3 ) $=
    ( cr wcel wa c3 wceq cc0 caddc co clt wbr simpr cc simpl id syl recn addrid breq1d mpbid breq2d ) ACDZBCDZEZBFGZEZAHIJZBKLZEZABKLZAFKLUJUIUKUGUIMUJUHABKUJANDZUHAGUJUCULUJUGUCUGUIOZUGUEUCUEUFOUEUCUCUCUDOUCPQQQARQASQTUAUJBFAKUJUGUFUMUEUFMQUBUA $.
$}
