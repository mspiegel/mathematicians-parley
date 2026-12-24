$( tests/elaborator/textbook-exercise-shapes/a-join-turned-without-its-one, elaborated from tests/elaborator/textbook-exercise-shapes.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.elaborator.textbook-exercise-shapes.a-join-turned-without-its-one $p |- ( ( ( A e. RR /\ B e. RR ) /\ ( A x. 1 ) = B ) -> B = A ) $=
    ( cr wcel wa c1 cmul co wceq simpr cc simpl id syl recn mulrid eqeq1d mpbid wb eqcom a1i bicomd ) ACDZBCDZEZAFGHZBIZEZABIZBAIZUHUGUIUEUGJUHUFABUHAKDZUFAIUHUCUKUHUEUCUEUGLUEUCUCUCUDLUCMNNAONAPNQRUHUJUIUJUISUHBATUAUBR $.
$}
