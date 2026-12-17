$( tests/elaborator/identity-elements/arithmetic-link/control, elaborated from tests/elaborator/identity-elements/arithmetic-link.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/definitions.mm $]

${
  tests.elaborator.identity-elements.arithmetic-link.control $p |- ( ( ( A e. ZZ /\ B e. ZZ ) /\ B = ( A + ( 1 + 1 ) ) ) -> B = ( A + 2 ) ) $=
    ( cz wcel wa c1 caddc co wceq c2 simpr eqid oveq12i 1p1e2 eqtri eqtr4i a1i oveq2d eqtrd ) ACDZBCDZEZBAFFGHZGHZIZEZBUDAJGHUBUEKUFUCJAGUCJIUFUCJJUCUCJFFFFGFLZUGMNOJLPQRS $.
$}
