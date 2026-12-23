$( tests/stdlib/geometry/distance-symmetric, elaborated from tests/stdlib/geometry.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.stdlib.geometry.distance-symmetric $p |- ( ( A e. CC /\ B e. CC ) -> ( abs ` ( A - B ) ) = ( abs ` ( B - A ) ) ) $=
    ( cc wcel wa cmin co cabs cfv wceq simpl id syl simpr jca abssub ) ACDZBCDZEZSABFGHIBAFGHIJSQRSQQQRKQLMQRNOABPM $.
$}
