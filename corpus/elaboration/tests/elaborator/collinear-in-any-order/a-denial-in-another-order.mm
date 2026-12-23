$( tests/elaborator/collinear-in-any-order/a-denial-in-another-order, elaborated from tests/elaborator/collinear-in-any-order.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/proved.mm $]

${
  tests.elaborator.collinear-in-any-order.a-denial-in-another-order $p |- ( ( ( ( ( ( A e. CC /\ B e. CC ) /\ C e. CC ) /\ D e. CC ) /\ ( ( ( -. A = B /\ -. B = C ) /\ -. A = C ) /\ -. ( ( C - A ) / ( B - A ) ) e. RR ) ) /\ ( C = D \/ ( ( B - C ) / ( D - C ) ) e. RR ) ) -> -. A = D ) $=
    ( cc wcel wa wceq wn cmin co cdiv cr wo simpl simpr syl eqcomd eqeq2d oveq1d oveq2d eleq1d orbi12d mpbid w3a wi id 3jca gcolrotate mpd wb gtridef a1i simprd pm2.21dd ex pm2.01d ) AEFZBEFZGZCEFZGZDEFZGZABHZIZBCHZIZGZACHZIZGZCAJKZBAJKZLKZMFZIZGZGZCDHZBCJKZDCJKZLKZMFZNZGZADHZWFWGWGIZWFWGGZVEVPNZWHWICAHZWAACJKZLKZMFZNZWJWIWEWOWIWFWEWFWGOZVSWEPQWIVTWKWDWNWIDACWIADWFWGPZRZSWIWCWMMWIWBWLWALWIDACJWRTUAUBUCUDWIVAURUSUEWOWJUFWIVAURUSWIWFVAWPWFVSVAVSWEOZVSVDVAVDVROZVDVBVAVBVCOZUTVAPQQQQWIWFURWPWFVSURWSVSVDURWTVDVBURXAVBUTURUTVAOZUTURURURUSOURUGQQQQQQWIWFUSWPWFVSUSWSVSVDUSWTVDVBUSXAVBUTUSXBURUSPQQQQQUHCABUIQUJWIVLWJIZWIVRVLXCGZWIWFVRWPWFVSVRWSVDVRPQQVRXDUKWIABCULUMUDUNUOUPUQ $.
$}
