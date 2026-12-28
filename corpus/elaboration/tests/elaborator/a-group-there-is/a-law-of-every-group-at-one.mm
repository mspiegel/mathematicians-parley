$( tests/elaborator/a-group-there-is/a-law-of-every-group-at-one, elaborated from tests/elaborator/a-group-there-is.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  $d j k m $.
  $d A j k m $.
  $d B j k m $.
  tests.elaborator.a-group-there-is.a-law-of-every-group-at-one $p |- ( ( ( A e. Grp /\ A. m e. Grp A. k e. ( Base ` m ) ( k ( +g ` m ) ( 0g ` m ) ) = k ) /\ B e. ( Base ` A ) ) -> ( B ( +g ` A ) ( 0g ` A ) ) = B ) $=
    ( cgrp wcel cv c0g cfv cplusg co wceq cbs wral wa vj simpl simpr syl wi id fveq2d eqidd oveq123d eqeq1d raleqbidv rspcv mpd oveq1d eqeq12d ralrimiva cbvralvw sylib ) AEFZCGZDGZHIZUPJIZKZUOLZCUPMIZNZDENZOZBAMIZFZOZUOAHIZAJIZKZUOLZCVENZBVHVIKZBLZVGPGZVHVIKZVOLZPVENVLVGVQPVEVGVOVEFZOZVLVQVSVCVLVSVGVCVGVRQZVGVDVCVDVFQZUNVCRSSVSUNVCVLTVSVGUNVTVGVDUNWAVDUNUNUNVCQUNUASSSVBVLDAEUPALZUTVKCVAVEWBUPAMWBUAZUBWBUSVJUOWBUOUOUQVHURVIWBUPAJWCUBWBUOUCWBUPAHWCUBUDUEUFUGSUHVSVRVLVQTVGVRRVKVQCVOVEUOVOLZVJVPUOVOWDUOVOVHVIWDUAZUIWEUJUGSUHUKVQVKPCVEVOUOLZVPVJVOUOWFVOUOVHVIWFUAZUIWGUJULUMVGVFVLVNTVDVFRVKVNCBVEUOBLZVJVMUOBWHUOBVHVIWHUAZUIWIUJUGSUH $.
$}
