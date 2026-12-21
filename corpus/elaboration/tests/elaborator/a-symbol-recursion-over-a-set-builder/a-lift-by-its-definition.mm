$( tests/elaborator/a-symbol-recursion-over-a-set-builder/a-lift-by-its-definition, elaborated from tests/elaborator/a-symbol-recursion-over-a-set-builder.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/definitions.mm $]

${
  $d c j k m p q $.
  $d A c j k m p q $.
  tests.elaborator.a-symbol-recursion-over-a-set-builder.a-lift-by-its-definition $p |- ( A : RR --> RR -> ( m e. { c e. RR | 0 < c } |-> ( ( A ` m ) + 1 ) ) = ( j e. { k e. RR | 0 < k } |-> ( ( A ` j ) + 1 ) ) ) $=
    ( cr wf cc0 cv clt wbr crab cfv c1 caddc co cmpt wceq eqid a1i vq vp id breq2d cbvrabv mpteq1i fveq2d oveq1d cbvmptv eqtri eqtr4i eqtrd ) FFAGZDHEIZJKZEFLZDIZAMZNOPZQZUTBHCIZJKZCFLZBIZAMZNOPZQZUTUTRUMUTSTUTVGRUMUTUAHUBIZJKZUBFLZUAIZAMZNOPZQZVGUTDVJUSQVNDUPVJUSUOVIEUBFUNVHRZUNVHHJVOUCUDUEUFDUAVJUSVMUQVKRZURVLNOVPUQVKAVPUCUGUHUIUJVGBVJVFQVNBVCVJVFVBVICUBFVAVHRZVAVHHJVQUCUDUEUFBUAVJVFVMVDVKRZVEVLNOVRVDVKAVRUCUGUHUIUJUKTUL $.
$}
