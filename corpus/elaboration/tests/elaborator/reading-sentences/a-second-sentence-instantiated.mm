$( tests/elaborator/reading-sentences/a-second-sentence-instantiated, elaborated from tests/elaborator/reading-sentences.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  $d A x $.
  $d B x $.
  tests.elaborator.reading-sentences.a-second-sentence-instantiated $p |- ( ( ( A e. RR /\ B e. RR ) /\ ( A = 1 /\ A. x e. RR ( x x. 0 ) = 0 ) ) -> ( B x. 0 ) = 0 ) $=
    ( cr wcel wa c1 wceq cv cc0 cmul co wral simpr syl wi simpl id oveq1d eqeq1d rspcv mpd ) BDEZCDEZFZBGHZAIZJKLZJHZADMZFZFZUJCJKLZJHZULUKUJUEUKNUFUJNOULUDUJUNPULUEUDUEUKQUCUDNOUIUNACDUGCHZUHUMJUOUGCJKUORSTUAOUB $.
$}
