$( tests/elaborator/a-symbol-recursion-over-a-set-builder/a-lift-by-its-definition, elaborated from tests/elaborator/a-symbol-recursion-over-a-set-builder.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  $d c j k m p q $.
  $d A c j k m p q $.
  tests.elaborator.a-symbol-recursion-over-a-set-builder.a-lift-by-its-definition $p |- ( A : RR --> RR -> ( m e. { c e. RR | 0 < c } |-> ( ( A ` m ) + 1 ) ) = ( j e. { k e. RR | 0 < k } |-> ( ( A ` j ) + 1 ) ) ) $=
    ( cr wf cc0 cv clt wbr crab cfv c1 caddc co cmpt wceq eqid a1i vq vp id breq2d cbvrabv mpteq1i fveq2d oveq1d cbvmptv eqtri eqtr4i eqtrd ) FFAGZDHEIZJKZEFLZDIZAMZNOPZQZUTBHCIZJKZCFLZBIZAMZNOPZQZUTUTRUMUTSTUTVGRUMUTUAHUBIZJKZUBFLZUAIZAMZNOPZQZVGUTDVJUSQVNDUPVJUSUOVIEUBFUNVHRZUNVHHJVOUCUDUEUFDUAVJUSVMUQVKRZURVLNOVPUQVKAVPUCUGUHUIUJVGBVJVFQVNBVCVJVFVBVICUBFVAVHRZVAVHHJVQUCUDUEUFBUAVJVFVMVDVKRZVEVLNOVRVDVKAVRUCUGUHUIUJUKTUL $.
$}
