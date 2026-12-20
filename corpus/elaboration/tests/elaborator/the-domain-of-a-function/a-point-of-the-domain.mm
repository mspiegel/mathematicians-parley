$( tests/elaborator/the-domain-of-a-function/a-point-of-the-domain, elaborated from tests/elaborator/the-domain-of-a-function.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/definitions.mm $]

${
  tests.elaborator.the-domain-of-a-function.a-point-of-the-domain $p |- ( ( ( A e. ~P RR /\ B : A --> RR ) /\ C e. dom B ) -> C e. A ) $=
    ( cr cpw wcel wf wa cdm simpr wceq simpl syl fdm eleq2d mpbid ) ADEZFZADBGZHZCBIZFZHZUBCAFTUBJUCUAACUCSUAAKUCTSTUBLRSJMADBNMOP $.
$}
