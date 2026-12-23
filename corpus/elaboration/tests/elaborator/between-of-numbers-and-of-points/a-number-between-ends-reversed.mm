$( tests/elaborator/between-of-numbers-and-of-points/a-number-between-ends-reversed, elaborated from tests/elaborator/between-of-numbers-and-of-points.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.elaborator.between-of-numbers-and-of-points.a-number-between-ends-reversed $p |- ( ( ( ( ( A e. RR /\ B e. RR ) /\ C e. RR ) /\ B < C ) /\ C < A ) -> ( ( A < C /\ C < B ) \/ ( B < C /\ C < A ) ) ) $=
    ( cr wcel wa clt wbr wo simpl simpr syl jca olc wb biid a1i mpbird ) ADEZBDEZFZCDEZFZBCGHZFZCAGHZFZACGHZCBGHZFZUDUFFZIZULUGUKULUGUDUFUGUEUDUEUFJUCUDKLUEUFKMUKUJNLULULOUGULPQR $.
$}
