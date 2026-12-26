$( tests/elaborator/an-identity-a-substitution-makes/an-identity-a-substitution-makes-at-a-value, elaborated from tests/elaborator/an-identity-a-substitution-makes.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.elaborator.an-identity-a-substitution-makes.an-identity-a-substitution-makes-at-a-value $p |- ( ( ( A : ZZ --> RR /\ B e. ZZ ) /\ ( 1 ^ B ) = 1 ) -> ( ( A ` 0 ) x. ( 1 ^ B ) ) = ( A ` 0 ) ) $=
    ( cz cr wf wcel wa c1 cexp co wceq cc0 cfv cmul simpr oveq2d cc simpl id syl 0z a1i ffvelcdm syl2anc recn mulrid eqtrd ) CDAEZBCFZGZHBIJZHKZGZLAMZUKNJUNHNJZUNUMUKHUNNUJULOPUMUNQFZUOUNKUMUNDFZUPUMUHLCFZUQUMUJUHUJULRUJUHUHUHUIRUHSTTURUMUAUBCDLAUCUDUNUETUNUFTUG $.
$}
