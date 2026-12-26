$( tests/elaborator/the-domain-of-a-function/a-point-of-the-domain, elaborated from tests/elaborator/the-domain-of-a-function.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.elaborator.the-domain-of-a-function.a-point-of-the-domain $p |- ( ( ( A e. ~P RR /\ B : A --> RR ) /\ C e. dom B ) -> C e. A ) $=
    ( cr cpw wcel wf wa cdm simpr wceq simpl syl fdm eleq2d mpbid ) ADEZFZADBGZHZCBIZFZHZUBCAFTUBJUCUAACUCSUAAKUCTSTUBLRSJMADBNMOP $.
$}
