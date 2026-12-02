$( tests/elaborator/a-cancelled-factor-against-a-dropped-one/the-one-dropped-on-the-left, elaborated from tests/elaborator/a-cancelled-factor-against-a-dropped-one.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/definitions.mm $]

${
  tests.elaborator.a-cancelled-factor-against-a-dropped-one.the-one-dropped-on-the-left $p |- ( ( ( ( A e. RR /\ B e. RR ) /\ -. A = 0 ) /\ A = ( B x. A ) ) -> 1 = B ) $=
    ( cr wcel wa cc0 wceq wn cmul co c1 cc 1re a1i recn syl simpl simpr id wne wb df-ne mpbird mullid eqcomd eqeq1d mpbid mulcan2ad ) ACDZBCDZEZAFGZHZEZABAIJZGZEZKBAUQKCDZKLDURUQMNKOPUQUJBLDUQUNUJUNUPQZUNUKUJUKUMQZUIUJRPPBOPUQUIALDZUQUNUIUSUNUKUIUTUKUIUIUIUJQZUISZPZPZPZAOZPZUQAFTZUMUQUNUMUSUKUMRPVIUMUAUQAFUBNUCUQUPKAIJZUOGUNUPRUQAVJUOUQVJAUQVAVJAGVHAUDPUEUFUGUH $.
$}
