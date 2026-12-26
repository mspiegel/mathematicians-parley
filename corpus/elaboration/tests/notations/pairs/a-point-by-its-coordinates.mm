$( tests/notations/pairs/a-point-by-its-coordinates, elaborated from tests/notations/pairs.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.notations.pairs.a-point-by-its-coordinates $p |- ( ( ( ( A e. CC /\ B e. CC ) /\ A = ( 1 + ( _i x. 2 ) ) ) /\ ( abs ` ( A - B ) ) = 3 ) -> ( abs ` ( ( 1 + ( _i x. 2 ) ) - B ) ) = 3 ) $=
    ( cc wcel wa c1 ci c2 cmul co caddc wceq cmin cabs cfv c3 simpr simpl syl oveq1d fveq2d eqeq1d mpbid ) ACDZBCDZEZAFGHIJZKJZLZEZABMJZNOZPLZEZUMUHBMJZNOZPLUJUMQUNULUPPUNUKUONUNAUHBMUNUJUIUJUMRUFUIQSTUAUBUC $.
$}
