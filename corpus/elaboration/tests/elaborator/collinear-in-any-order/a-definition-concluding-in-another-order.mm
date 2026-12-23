$( tests/elaborator/collinear-in-any-order/a-definition-concluding-in-another-order, elaborated from tests/elaborator/collinear-in-any-order.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/proved.mm $]

${
  tests.elaborator.collinear-in-any-order.a-definition-concluding-in-another-order $p |- ( ( ( ( A e. CC /\ B e. CC ) /\ C e. CC ) /\ ( ( ( -. A = B /\ -. B = C ) /\ -. A = C ) /\ -. ( ( C - A ) / ( B - A ) ) e. RR ) ) -> -. ( B = C \/ ( ( A - B ) / ( C - B ) ) e. RR ) ) $=
    ( cc wcel wa wceq wn cmin co cdiv cr wo simpr wb gtridef a1i mpbid simprd w3a wi simpl syl id 3jca gcolrotate syld mtod ) ADEZBDEZFZCDEZFZABGZHZBCGZHZFZACGZHZFZCAIJZBAIJZKJZLEZHZFZFZUPABIJZCBIJZKJZLEZMZUNVEMZVHVAVNHZVHVGVAVOFZUMVGNVGVPOVHABCPQRSVHVMCAGZBCIJZACIJZKJZLEZMZVNVHUJULUITVMWBUAVHUJULUIVHUMUJUMVGUBZUMUKUJUKULUBZUIUJNZUCZUCZVHUMULWCUKULNZUCZVHUMUIWCUMUKUIWDUKUIUIUIUJUBZUIUDZUCZUCZUCZUEBCAUFUCVHULUIUJTWBVNUAVHULUIUJWIWNWGUECABUFUCUGUH $.
$}
