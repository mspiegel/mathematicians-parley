$( tests/elaborator/a-hypothesis-letter-from-a-triangle/a-hypothesis-letter-from-the-whole-triangle, elaborated from tests/elaborator/a-hypothesis-letter-from-a-triangle.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/proved.mm $]

${
  tests.elaborator.a-hypothesis-letter-from-a-triangle.a-hypothesis-letter-from-the-whole-triangle $p |- ( ( ( ( ( ( A e. CC /\ B e. CC ) /\ C e. CC ) /\ D e. CC ) /\ ( ( ( -. A = B /\ -. B = C ) /\ -. A = C ) /\ -. ( ( C - A ) / ( B - A ) ) e. RR ) ) /\ ( B =/= D /\ ( ( C - D ) / ( B - D ) ) e. RR /\ ( ( C - D ) / ( B - D ) ) < 0 ) ) -> ( ( ( -. A = B /\ -. B = D ) /\ -. A = D ) /\ -. ( ( D - A ) / ( B - A ) ) e. RR ) ) $=
    ( cc wcel wa wceq wn cmin co cdiv cr wne cc0 clt wbr w3a simpr simp1d wb df-ne a1i mpbid mpbird simp2d simp3d 3jca wi simpl syl simpld bicomd simprd jca id gtriside mpd ) AEFZBEFZGZCEFZGZDEFZGZABHZIZBCHZIZGZACHZIZGZCAJKZBAJKZLKZMFZIZGZGZBDNZCDJKZBDJKZLKZMFZWDOPQZRZGZWGVGBDHZIZGZADHZIZGZDAJKZVOLKZMFZIZGZWHWAWEWFWHWAWJWHWAWJWHWAWEWFVTWGSZTWAWJUAZWHBDUBZUCZUDXCUEWHWAWEWFWTUFWHWAWEWFWTUGUHWHVSWGWSUIZWHVMVRWHVJVLWHVGVIWHABNZVGWHVGXEWHVGVIWHVJVLWHVMVRWHVTVSVTWGUJZVEVSSZUKZULZULZULWHXEVGXEVGUAZWHABUBZUCZUMUDXMUDWHBCNZVIWHVIXNWHVGVIXJUNWHXNVIXNVIUAZWHBCUBZUCZUMUDXQUDUOWHACNZVLWHVLXRWHVJVLXIUNWHXRVLXRVLUAZWHACUBZUCZUMUDYAUDUOWHVMVRXHUNUOWHVDVSXDUIZWHVTVDXFVTVEVDVEVSUJZVCVDSUKUKWHVBVDYBUIZWHVTVBXFVTVEVBYCVEVCVBVCVDUJZVAVBSUKUKUKWHUTVBYDUIZWHVTUTXFVTVEUTYCVEVCUTYEVCVAUTVAVBUJZUSUTSUKUKUKUKWHUSUTYFUIWHVTUSXFVTVEUSYCVEVCUSYEVCVAUSYGVAUSUSUSUTUJUSUPUKUKUKUKUKABCDUQUKURURURURUR $.
$}
