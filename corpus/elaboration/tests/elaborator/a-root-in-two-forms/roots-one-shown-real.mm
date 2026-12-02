$( tests/elaborator/a-root-in-two-forms/roots-one-shown-real, elaborated from tests/elaborator/a-root-in-two-forms.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/definitions.mm $]

${
  tests.elaborator.a-root-in-two-forms.roots-one-shown-real $p |- ( ( ( ( A e. RR /\ B e. RR ) /\ 0 <_ B ) /\ ( ( sqrt ` A ) ^ 2 ) = A ) -> ( ( sqrt ` A ) = ( sqrt ` B ) <-> A = B ) ) $=
    ( cr wcel wa cc0 cle wbr csqrt cfv c2 cexp co wceq simpl simpr syl oveq1d eqeq1d mpbid eqcomd jca resqrtth eqtrd fveq2d impbida ) ACDZBCDZEZFBGHZEZAIJZKLMZANZEZULBIJZNZABNZUOUQEZAUPKLMZBUSUTAUSUNUTANUSUOUNUOUQOZUKUNPQUSUMUTAUSULUPKLUOUQPRSTUAUSUHUJEUTBNUSUHUJUSUOUHVAUOUKUHUKUNOZUKUIUHUIUJOUGUHPQQQUSUOUJVAUOUKUJVBUIUJPQQUBBUCQUDUOUREABIUOURPUEUF $.
$}
