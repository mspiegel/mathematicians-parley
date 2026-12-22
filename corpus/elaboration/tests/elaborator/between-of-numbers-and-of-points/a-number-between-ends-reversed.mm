$( tests/elaborator/between-of-numbers-and-of-points/a-number-between-ends-reversed, elaborated from tests/elaborator/between-of-numbers-and-of-points.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/definitions.mm $]

${
  tests.elaborator.between-of-numbers-and-of-points.a-number-between-ends-reversed $p |- ( ( ( ( ( A e. RR /\ B e. RR ) /\ C e. RR ) /\ B < C ) /\ C < A ) -> ( ( A < C /\ C < B ) \/ ( B < C /\ C < A ) ) ) $=
    ( cr wcel wa clt wbr wo simpl simpr syl jca olc wb biid a1i mpbird ) ADEZBDEZFZCDEZFZBCGHZFZCAGHZFZACGHZCBGHZFZUDUFFZIZULUGUKULUGUDUFUGUEUDUEUFJUCUDKLUEUFKMUKUJNLULULOUGULPQR $.
$}
