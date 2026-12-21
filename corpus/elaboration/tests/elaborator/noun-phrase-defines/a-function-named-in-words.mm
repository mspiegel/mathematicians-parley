$( tests/elaborator/noun-phrase-defines/a-function-named-in-words, elaborated from tests/elaborator/noun-phrase-defines.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/definitions.mm $]

${
  $d k m x $.
  $d A k m x $.
  $d B k m x $.
  tests.elaborator.noun-phrase-defines.a-function-named-in-words $p |- ( ( A : RR --> RR /\ B e. RR ) -> ( x e. RR |-> ( A ` ( x + B ) ) ) = ( m e. RR |-> ( A ` ( m + B ) ) ) ) $=
    ( cr wf wcel wa cv caddc co cfv cmpt wceq eqid a1i vk id oveq1d fveq2d cbvmptv eqtr4i eqtrd ) EEBFZCEGZHZAEAIZCJKZBLZMZUJDEDIZCJKZBLZMZUJUJNUFUJOPUJUNNUFUJQEQIZCJKZBLZMUNAQEUIUQUGUONZUHUPBURUGUOCJURRSTUADQEUMUQUKUONZULUPBUSUKUOCJUSRSTUAUBPUC $.
$}
