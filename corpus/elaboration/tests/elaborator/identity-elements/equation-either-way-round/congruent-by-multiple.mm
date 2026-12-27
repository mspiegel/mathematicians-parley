$( tests/elaborator/identity-elements/equation-either-way-round/congruent-by-multiple, elaborated from tests/elaborator/identity-elements/equation-either-way-round.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  $d k m n $.
  $d A k m n $.
  $d B k m n $.
  $d C k m n $.
  $d D k m n $.
  tests.elaborator.identity-elements.equation-either-way-round.congruent-by-multiple $p |- ( ( ( ( ( A e. ZZ /\ B e. ZZ ) /\ C e. NN ) /\ D e. ZZ ) /\ ( A - B ) = ( C x. D ) ) -> C || ( A - B ) ) $=
    ( cz wcel wa cn cmin co cmul wceq cdvds wbr vn cv wrex vk simpl simpr syl jca id oveq2d eqeq2d rspcev wb eqcom a1i rexbidva mpbid cc nncn zcn mulcomd eqeq1d vm oveq1d cbvrexvw bitr4i nnz zsubcld divides mpbird ) AEFZBEFZGZCHFZGZDEFZGZABIJZCDKJZLZGZCVLMNZOPZCKJZVLLZOEQZVORPZCKJZVLLZREQZVTVOCWAKJZVLLZREQZWDVOVLWELZREQZWGVOVJVNGWIVOVJVNVOVKVJVKVNSZVIVJTUAVKVNTUBWHVNRDEWADLZWEVMVLWKWADCKWKUCUDUEUFUAVOWHWFREWHWFUGVOWAEFZGZVLWEUHUIUJUKVOWFWCREWMWEWBVLWMCWAWMVHCULFWMVOVHVOWLSVOVKVHWJVKVIVHVIVJSZVGVHTZUAZUAZUACUMUAWMWLWAULFVOWLTWAUNUAUOUPUJUKWDVTUGVOWDUQPZCKJZVLLZUQEQVTWCWTRUQEWAWRLZWBWSVLXAWAWRCKXAUCURUPUSVSWTOUQEVQWRLZVRWSVLXBVQWRCKXBUCURUPUSUTUIUKVOCEFZVLEFZGVPVTUGVOXCXDVOVHXCWQCVAUAVOABVOVKVEWJVKVIVEWNVIVGVEVGVHSZVGVEVEVEVFSVEUCUAUAUAUAVOVKVFWJVKVIVFWNVIVGVFXEVEVFTUAUAUAVBUBOCVLVCUAVD $.
$}
