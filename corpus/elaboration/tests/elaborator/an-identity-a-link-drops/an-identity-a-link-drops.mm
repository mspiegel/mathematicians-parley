$( tests/elaborator/an-identity-a-link-drops/an-identity-a-link-drops, elaborated from tests/elaborator/an-identity-a-link-drops.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.elaborator.an-identity-a-link-drops.an-identity-a-link-drops $p |- ( ( ( A : ZZ --> RR /\ B e. ZZ ) /\ ( ( A ` B ) x. ( 1 ^ B ) ) = ( ( A ` B ) x. 1 ) ) -> ( ( A ` B ) x. ( 1 ^ B ) ) = ( A ` B ) ) $=
    ( cz cr wf wcel wa cfv c1 cexp co cmul wceq simpr cc simpl id syl ffvelcdm syl2anc recn mulrid eqeq2d mpbid ) CDAEZBCFZGZBAHZIBJKZLKZUHILKZMZGZULUJUHMUGULNUMUKUHUJUMUHOFZUKUHMUMUHDFZUNUMUEUFUOUMUGUEUGULPZUGUEUEUEUFPUEQRRUMUGUFUPUEUFNRCDBASTUHUARUHUBRUCUD $.
$}
