$( tests/stdlib/geometry/cosine-right-triangle, elaborated from tests/stdlib/geometry.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/proved.mm $]

${
  tests.stdlib.geometry.cosine-right-triangle $p |- ( ( ( ( ( ( ( A e. CC /\ B e. CC ) /\ C e. CC ) /\ -. A = C ) /\ -. B = C ) /\ -. A = B ) /\ ( abs ` ( ( A - C ) ang ( B - C ) ) ) = ( ( ; 9 0 x. _pi ) / ; ; 1 8 0 ) ) -> ( abs ` ( B - C ) ) = ( ( abs ` ( B - A ) ) x. ( cos ` ( abs ` ( ( C - B ) ang ( A - B ) ) ) ) ) ) $=
    ( cc wcel wa wceq wn cmin co cang cabs cfv c9 cc0 cdc cpi cmul c1 c8 cdiv ccos simpr wi wne simpl syl wb df-ne a1i bicomd mpbid jca w3a id 3jca gcosrt mpd ) ADEZBDEZFZCDEZFZACGZHZFZBCGZHZFZABGZHZFZACIJZBCIJZKJZLMZNOPZQRJZSTPZOPZUAJZGZFZWBVNLMZBAIJZLMZCBIJZABIJZKJZLMZUBMZRJZGZVLWBUCWCVEVHFZWBWMUDZWCVEVHWCACUEZVEWCVEWPWCVLVEVLWBUFZVLVIVEVIVKUFZVIVFVEVFVHUFZVCVEUCUGUGUGWCWPVEWPVEUHZWCACUIZUJZUKULXBULWCBCUEZVHWCVHXCWCVLVHWQVLVIVHWRVFVHUCUGUGWCXCVHXCVHUHZWCBCUIZUJZUKULXFULUMWCUSUTVBUNWNWOUDWCUSUTVBWCVLUSWQVLVIUSWRVIVFUSWSVFVCUSVCVEUFZVCVAUSVAVBUFZVAUSUSUSUTUFUSUOUGUGUGUGUGUGWCVLUTWQVLVIUTWRVIVFUTWSVFVCUTXGVCVAUTXHUSUTUCUGUGUGUGUGWCVLVBWQVLVIVBWRVIVFVBWSVFVCVBXGVAVBUCUGUGUGUGUPABCUQUGURUR $.
$}
