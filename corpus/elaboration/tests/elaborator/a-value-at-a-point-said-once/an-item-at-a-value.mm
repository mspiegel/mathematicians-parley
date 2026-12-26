$( tests/elaborator/a-value-at-a-point-said-once/an-item-at-a-value, elaborated from tests/elaborator/a-value-at-a-point-said-once.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.elaborator.a-value-at-a-point-said-once.an-item-at-a-value $p |- ( ( A : NN --> RR /\ B e. NN ) -> ( abs ` ( A ` B ) ) e. RR ) $=
    ( cn cr wf wcel wa cfv cc cabs simpl id syl simpr ffvelcdm syl2anc recn abscl ) CDAEZBCFZGZBAHZIFZUBJHDFUAUBDFZUCUASTUDUASSSTKSLMSTNCDBAOPUBQMUBRM $.
$}
