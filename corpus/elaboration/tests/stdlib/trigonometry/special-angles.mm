$( tests/stdlib/trigonometry/special-angles, elaborated from tests/stdlib/trigonometry.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/proved.mm $]

${
  tests.stdlib.trigonometry.special-angles $p |- ( ( ( ( cos ` ( ( ; 9 0 x. _pi ) / ; ; 1 8 0 ) ) = 0 /\ ( sin ` ( ( ; 9 0 x. _pi ) / ; ; 1 8 0 ) ) = 1 ) /\ ( cos ` ( ( ; 6 0 x. _pi ) / ; ; 1 8 0 ) ) = ( 1 / 2 ) ) /\ ( sin ` ( ( ; 3 0 x. _pi ) / ; ; 1 8 0 ) ) = ( 1 / 2 ) ) $=
    ( c9 cc0 cdc cpi cmul co c1 c8 cdiv ccos cfv wceq csin wa c6 c2 c3 wtru gcos90 a1i gsin90 jca gcos60 gsin30 mptru ) ABCZDEFZGHCZBCZIFZJKZBLZUJMKZGLZNZOBCZDEFZUIIFZJKZGPIFZLZNZQBCZDEFZUIIFZMKZUTLZNRVBVGRUOVARULUNULRSTUNRUATUBVARUCTUBVGRUDTUBUE $.
$}
