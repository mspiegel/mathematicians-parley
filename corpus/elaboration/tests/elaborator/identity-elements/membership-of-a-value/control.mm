$( tests/elaborator/identity-elements/membership-of-a-value/control, elaborated from tests/elaborator/identity-elements/membership-of-a-value.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.elaborator.identity-elements.membership-of-a-value.control $p |- ( ( ( ( ( A e. _V /\ B e. _V ) /\ C : A --> B ) /\ D e. ZZ ) /\ ( C ` D ) e. RR ) -> ( ( C ` D ) + 1 ) e. RR ) $=
    ( cvv wcel wa wf cz cfv cr c1 simpr 1re a1i readdcld ) AEFZBEFZGZABCHZGZDIFZGZDCJZKFZGZUDLUCUEMLKFUFNOP $.
$}
