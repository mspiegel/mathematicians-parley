$( tests/elaborator/identity-elements/substitute-row/dropped, elaborated from tests/elaborator/identity-elements/substitute-row.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/definitions.mm $]

${
  tests.elaborator.identity-elements.substitute-row.dropped $p |- ( ( ( ( A e. RR /\ B e. RR ) /\ B = 3 ) /\ ( A + 0 ) < B ) -> A < 3 ) $=
    ( cr wcel wa c3 wceq cc0 caddc co clt wbr simpr cc simpl id syl recn addrid breq1d mpbid breq2d ) ACDZBCDZEZBFGZEZAHIJZBKLZEZABKLZAFKLUJUIUKUGUIMUJUHABKUJANDZUHAGUJUCULUJUGUCUGUIOZUGUEUCUEUFOUEUCUCUCUDOUCPQQQARQASQTUAUJBFAKUJUGUFUMUEUFMQUBUA $.
$}
