$( tests/elaborator/a-cancelled-factor-against-a-dropped-one/the-one-dropped-on-the-left, elaborated from tests/elaborator/a-cancelled-factor-against-a-dropped-one.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.elaborator.a-cancelled-factor-against-a-dropped-one.the-one-dropped-on-the-left $p |- ( ( ( ( A e. RR /\ B e. RR ) /\ -. A = 0 ) /\ A = ( B x. A ) ) -> 1 = B ) $=
    ( cr wcel wa cc0 wceq wn cmul co c1 cc 1re a1i recn syl simpl simpr id wne wb df-ne mpbird mullid eqcomd eqeq1d mpbid mulcan2ad ) ACDZBCDZEZAFGZHZEZABAIJZGZEZKBAUQKCDZKLDURUQMNKOPUQUJBLDUQUNUJUNUPQZUNUKUJUKUMQZUIUJRPPBOPUQUIALDZUQUNUIUSUNUKUIUTUKUIUIUIUJQZUISZPZPZPZAOZPZUQAFTZUMUQUNUMUSUKUMRPVIUMUAUQAFUBNUCUQUPKAIJZUOGUNUPRUQAVJUOUQVJAUQVAVJAGVHAUDPUEUFUGUH $.
$}
