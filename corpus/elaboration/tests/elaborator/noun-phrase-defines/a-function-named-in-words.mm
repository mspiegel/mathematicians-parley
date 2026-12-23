$( tests/elaborator/noun-phrase-defines/a-function-named-in-words, elaborated from tests/elaborator/noun-phrase-defines.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  $d k m x $.
  $d A k m x $.
  $d B k m x $.
  tests.elaborator.noun-phrase-defines.a-function-named-in-words $p |- ( ( A : RR --> RR /\ B e. RR ) -> ( x e. RR |-> ( A ` ( x + B ) ) ) = ( m e. RR |-> ( A ` ( m + B ) ) ) ) $=
    ( cr wf wcel wa cv caddc co cfv cmpt wceq eqid a1i vk id oveq1d fveq2d cbvmptv eqtr4i eqtrd ) EEBFZCEGZHZAEAIZCJKZBLZMZUJDEDIZCJKZBLZMZUJUJNUFUJOPUJUNNUFUJQEQIZCJKZBLZMUNAQEUIUQUGUONZUHUPBURUGUOCJURRSTUADQEUMUQUKUONZULUPBUSUKUOCJUSRSTUAUBPUC $.
$}
