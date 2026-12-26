$( tests/stdlib/geometry/off-line-swap, elaborated from tests/stdlib/geometry.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/proved.mm $]

${
  tests.stdlib.geometry.off-line-swap $p |- ( ( ( ( ( ( A e. CC /\ B e. CC ) /\ C e. CC ) /\ -. A = B ) /\ -. A = C ) /\ -. ( A = B \/ ( ( C - A ) / ( B - A ) ) e. RR ) ) -> -. ( A = C \/ ( ( B - A ) / ( C - A ) ) e. RR ) ) $=
    ( cc wcel wa wceq wn cmin co cdiv cr wo simpl id syl simpr jca goffswap ) ADEZBDEZFZCDEZFZABGZHZFZACGZHZFZUECAIJZBAIJZKJZLEZMZHZFZUDUPFUHULUKKJLEMHUQUDUPUQUBUCUQTUAUQUJTUJUPNZUJUGTUGUINZUGUDTUDUFNZUDUBTUBUCNZUBTTTUANTOPPPPPUQUJUAURUJUGUAUSUGUDUAUTUDUBUAVATUAQPPPPRUQUJUCURUJUGUCUSUGUDUCUTUBUCQPPPRUJUPQRBCASP $.
$}
