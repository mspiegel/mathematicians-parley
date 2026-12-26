$( tests/stdlib/geometry/angle-real, elaborated from tests/stdlib/geometry.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/proved.mm $]

${
  tests.stdlib.geometry.angle-real $p |- ( ( ( ( ( ( A e. CC /\ B e. CC ) /\ C e. CC ) /\ -. A = B ) /\ -. C = B ) /\ -. A = C ) -> ( ( abs ` ( ( A - B ) ang ( C - B ) ) ) e. RR /\ 0 <_ ( abs ` ( ( A - B ) ang ( C - B ) ) ) ) ) $=
    ( cc wcel wa wceq wn cmin co cang cabs cfv cr cc0 cle wbr wne simpl simpr syl wb df-ne a1i bicomd mpbid jca w3a wi id 3jca gangbnd3 mpd simpld simprd ) ADEZBDEZFZCDEZFZABGZHZFZCBGZHZFZACGZHZFZABIJZCBIJZKJZLMZNEZOVMPQZVIVNVOVIVBVEFZVNVOFZVIVBVEVIABRZVBVIVBVRVIVFVBVFVHSZVFVCVBVCVESZUTVBTZUAZUAZVIVRVBVRVBUBZVIABUCZUDZUEZUFZWFUFZVICBRZVEVIVEWJVIVFVEVSVCVETZUAZVIWJVEWJVEUBZVICBUCZUDZUEZUFZWOUFZUGZVIUPUQUSUHZVPVQUIZVIUPUQUSVIVFUPVSVFVCUPVTVCUTUPUTVBSZUTURUPURUSSZURUPUPUPUQSZUPUJZUAZUAZUAZUAZUAZVIVFUQVSVFVCUQVTVCUTUQXBUTURUQXCUPUQTZUAZUAZUAZUAZVIVFUSVSVFVCUSVTVCUTUSXBURUSTZUAZUAZUAZUKZABCULZUAZUMZUNVIVNVOYCUOUG $.
$}
