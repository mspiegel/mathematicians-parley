$( tests/elaborator/a-requires-line-read-at-a-member/a-requires-line-from-a-for-all, elaborated from tests/elaborator/a-requires-line-read-at-a-member.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  $d A m $.
  tests.elaborator.a-requires-line-read-at-a-member.a-requires-line-from-a-for-all $p |- ( ( A e. NN /\ A. m e. NN 0 < ( 2 ^ m ) ) -> 0 < ( 1 / ( 2 ^ A ) ) ) $=
    ( cn wcel cc0 c2 cv cexp co clt wbr wral wa cr c1 cdiv 2re a1i cn0 simpl id syl nnnn0 reexpcld simpr wi wceq oveq2d breq2d rspcv mpd jca recgt0 ) ACDZEFBGZHIZJKZBCLZMZFAHIZNDZEUTJKZMEOUTPIJKUSVAVBUSFAFNDUSQRUSUNASDUSUNUNUNURTZUNUAZUBZAUCUBUDUSURVBUNURUEUSUNURVBUFVEUQVBBACUOAUGZUPUTEJVFUOAFHVFUAUHUIUJUBUKULUTUMUB $.
$}
