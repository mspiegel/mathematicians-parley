$( tests/elaborator/a-set-image-from-an-equation/a-set-image-from-an-equation, elaborated from tests/elaborator/a-set-image-from-an-equation.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  $d k n $.
  $d A k n $.
  $d B k n $.
  tests.elaborator.a-set-image-from-an-equation.a-set-image-from-an-equation $p |- ( ( ( A e. ZZ /\ B e. ZZ ) /\ B = ( 2 x. A ) ) -> B e. ran ( n e. ZZ |-> ( 2 x. n ) ) ) $=
    ( cz wcel wa c2 cmul co wceq cv cmpt crn vk wrex simpl id syl simpr jca oveq2d eqeq2d rspcev cvv wral wb ovex a1i ralrimiva cbvmptv elrnmptg mpbird ) ADEZBDEZFZBGAHIZJZFZBCDGCKZHIZLZMZEZBGNKZHIZJZNDOZURUMUQFVGURUMUQURUOUMUOUQPUOUMUMUMUNPUMQRRUOUQSTVFUQNADVDAJZVEUPBVHVDAGHVHQUAUBUCRURVEUDEZNDUEVCVGUFURVINDVIURVDDEFGVDHUGUHUINDVEBVAUDCNDUTVEUSVDJZUSVDGHVJQUAUJUKRUL $.
$}
