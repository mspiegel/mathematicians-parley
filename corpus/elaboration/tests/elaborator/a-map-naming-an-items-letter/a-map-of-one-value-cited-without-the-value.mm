$( tests/elaborator/a-map-naming-an-items-letter/a-map-of-one-value-cited-without-the-value, elaborated from tests/elaborator/a-map-naming-an-items-letter.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ tests/elaborator/a-map-naming-an-items-letter/a-map-of-one-value-is-real.mm $]

${
  $d A x $.
  $d B x $.
  tests.elaborator.a-map-naming-an-items-letter.a-map-of-one-value-cited-without-the-value $p |- ( ( A e. ~P RR /\ B e. RR ) -> A. x e. A ( ( x e. A |-> B ) ` x ) e. RR ) $=
    ( cr cpw wcel wa cv cmpt cfv wral simpl id syl simpr jca tests.elaborator.a-map-naming-an-items-letter.a-map-of-one-value-is-real ) BDEZFZCDFZGZUAAHABCIJDFABKUASTUASSSTLSMNSTOPABCQN $.
$}
