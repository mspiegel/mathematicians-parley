$( tests/stdlib/geometry/supplementary-angles, elaborated from tests/stdlib/geometry.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/proved.mm $]

${
  tests.stdlib.geometry.supplementary-angles $p |- ( ( ( ( ( ( ( ( A e. CC /\ B e. CC ) /\ C e. CC ) /\ D e. CC ) /\ ( A =/= B /\ ( ( C - B ) / ( A - B ) ) e. RR /\ ( ( C - B ) / ( A - B ) ) < 0 ) ) /\ -. D = B ) /\ -. D = A ) /\ -. D = C ) -> ( ( abs ` ( ( A - B ) ang ( D - B ) ) ) + ( abs ` ( ( D - B ) ang ( C - B ) ) ) ) = ( ( ; ; 1 8 0 x. _pi ) / ; ; 1 8 0 ) ) $=
    ( cc wcel wa wne cmin co cdiv cr cc0 clt wbr w3a wceq wn cang cabs cfv caddc c1 c8 cdc cpi cmul simpl simpr syl wb df-ne a1i mpbird wi simp1d mpbid simp2d simp3d 3jca id jca gsupp mpd ) AEFZBEFZGZCEFZGZDEFZGZABHZCBIJZABIJZKJZLFZVOMNOZPZGZDBQZRZGZDAQZRZGZDCQZRZGZDBHZVNDBIJZSJZTUAZWJVMSJZTUAZUBJZUCUDUEZMUEZUFUGJZWQKJZQZWHWIWAWHWEWAWEWGUHZWEWBWAWBWDUHZVSWAUIUJUJWIWAUKWHDBULUMUNWHVRWIWTUOZWHVLVPVQWHVLABQZRZWHVLXEWHVLVPVQWHWEVRXAWEWBVRXBWBVSVRVSWAUHZVKVRUIZUJZUJZUJZUPVLXEUKZWHABULZUMZUQXMUNWHVLVPVQXJURWHVLVPVQXJUSUTWHVGVHVJGZGVRXCUOWHVGXNWHVEVFWHWEVEXAWEWBVEXBWBVSVEXFVSVKVEVKVRUHZVKVIVEVIVJUHZVIVGVEVGVHUHZVGVEVEVEVFUHVEVAUJUJUJUJUJUJUJWHWEVFXAWEWBVFXBWBVSVFXFVSVKVFXOVKVIVFXPVIVGVFXQVEVFUIUJUJUJUJUJUJVBWHVHVJWHWEVHXAWEWBVHXBWBVSVHXFVSVKVHXOVKVIVHXPVGVHUIUJUJUJUJUJWHWEVJXAWEWBVJXBWBVSVJXFVSVKVJXOVIVJUIUJUJUJUJVBVBABCDVCUJVDVD $.
$}
