$( tests/elaborator/an-obtained-equation-turned-round/two-functions-agree-somewhere, elaborated from tests/elaborator/an-obtained-equation-turned-round.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  $d A t $.
  $d B t $.
  $d C t $.
  tests.elaborator.an-obtained-equation-turned-round.two-functions-agree-somewhere $p |- ( ( ( ( ( A : RR --> RR /\ B : RR --> RR ) /\ C e. RR ) /\ ( A ` C ) = 0 ) /\ ( B ` C ) = 0 ) -> E. t e. RR ( A ` t ) = ( B ` t ) ) $=
    ( cr wf wa wcel cfv cc0 wceq cv wrex simpl simpr syl eqcomd eqtrd jca id fveq2d eqeq12d rspcev ) EEBFZEECFZGZDEHZGZDBIZJKZGZDCIZJKZGZUGUIULKZGALZBIZUPCIZKZAEMUNUGUOUNUKUGUKUMNZUKUHUGUHUJNUFUGOPPUNUIJULUNUKUJUTUHUJOPUNULJUKUMOQRSUSUOADEUPDKZUQUIURULVAUPDBVATZUAVAUPDCVBUAUBUCP $.
$}
