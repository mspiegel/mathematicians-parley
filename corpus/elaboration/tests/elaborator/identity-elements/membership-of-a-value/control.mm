$( tests/elaborator/identity-elements/membership-of-a-value/control, elaborated from tests/elaborator/identity-elements/membership-of-a-value.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/definitions.mm $]

${
  tests.elaborator.identity-elements.membership-of-a-value.control $p |- ( ( ( ( ( A e. _V /\ B e. _V ) /\ C : A --> B ) /\ D e. ZZ ) /\ ( C ` D ) e. RR ) -> ( ( C ` D ) + 1 ) e. RR ) $=
    ( cvv wcel wa wf cz cfv cr c1 simpr 1re a1i readdcld ) AEFZBEFZGZABCHZGZDIFZGZDCJZKFZGZUDLUCUEMLKFUFNOP $.
$}
