$( tests/stdlib/geometry/midpoint-unique, elaborated from tests/stdlib/geometry.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/proved.mm $]

${
  tests.stdlib.geometry.midpoint-unique $p |- ( ( ( ( ( ( A e. CC /\ B e. CC ) /\ C e. CC ) /\ D e. CC ) /\ ( ( A =/= C /\ ( ( B - C ) / ( A - C ) ) e. RR /\ ( ( B - C ) / ( A - C ) ) < 0 ) /\ ( abs ` ( A - C ) ) = ( abs ` ( C - B ) ) ) ) /\ ( ( A =/= D /\ ( ( B - D ) / ( A - D ) ) e. RR /\ ( ( B - D ) / ( A - D ) ) < 0 ) /\ ( abs ` ( A - D ) ) = ( abs ` ( D - B ) ) ) ) -> C = D ) $=
    ( cc wcel wa wne cmin co cdiv cr cc0 clt wbr w3a cabs cfv wceq wn simpl simpr syl simpld simp1d wb df-ne a1i mpbid mpbird simp2d simp3d 3jca simprd jca wi id gmiduniq mpd ) AEFZBEFZGZCEFZGZDEFZGZACHZBCIJZACIJZKJZLFZVJMNOZPZVIQRZCBIJZQRZSZGZGZADHZBDIJZADIJZKJZLFZWCMNOZPZWBQRZDBIJZQRZSZGZGZVRWKGZCDSZWLVRWKWLVMVQWLVGVKVLWLVGACSZTZWLVGWPWLVGVKVLWLVMVQWLVSVRVSWKUAZVFVRUBZUCZUDZUEVGWPUFZWLACUGZUHZUIXCUJWLVGVKVLWTUKWLVGVKVLWTULUMWLVMVQWSUNUOWLWFWJWLVTWDWEWLVTADSZTZWLVTXEWLVTWDWEWLWFWJVSWKUBZUDZUEVTXEUFZWLADUGZUHZUIXJUJWLVTWDWEXGUKWLVTWDWEXGULUMWLWFWJXFUNUOUOWLVBVCVEGZGWMWNUPWLVBXKWLUTVAWLVSUTWQVSVFUTVFVRUAZVFVDUTVDVEUAZVDVBUTVBVCUAZVBUTUTUTVAUAUTUQUCUCUCUCUCWLVSVAWQVSVFVAXLVFVDVAXMVDVBVAXNUTVAUBUCUCUCUCUOWLVCVEWLVSVCWQVSVFVCXLVFVDVCXMVBVCUBUCUCUCWLVSVEWQVSVFVEXLVDVEUBUCUCUOUOABCDURUCUS $.
$}
