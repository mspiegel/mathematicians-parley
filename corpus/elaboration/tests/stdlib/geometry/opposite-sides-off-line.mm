$( tests/stdlib/geometry/opposite-sides-off-line, elaborated from tests/stdlib/geometry.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/proved.mm $]

${
  tests.stdlib.geometry.opposite-sides-off-line $p |- ( ( ( ( ( A e. CC /\ B e. CC ) /\ C e. CC ) /\ D e. CC ) /\ ( ( Im ` ( ( C - A ) / ( B - A ) ) ) x. ( Im ` ( ( D - A ) / ( B - A ) ) ) ) < 0 ) -> ( ( -. A = B /\ -. ( A = B \/ ( ( C - A ) / ( B - A ) ) e. RR ) ) /\ -. ( A = B \/ ( ( D - A ) / ( B - A ) ) e. RR ) ) ) $=
    ( cc wcel wa cmin co cdiv cim cfv cmul cc0 clt wbr wceq wn cr wo wne simpl id syl simpr jca goppoffab wb df-ne a1i mpbid goppoffp goppoffq ) AEFZBEFZGZCEFZGZDEFZGZCAHIZBAHIZJIZKLZDAHIZVBJIZKLZMIZNOPZGZABQZRZVKVCSFZTZRZGVKVFSFZTZRZVJVLVOVJABUAZVLVJVJVSVJUTVIVJURUSVJUPUQVJUNUOVJUTUNUTVIUBZUTURUNURUSUBZURUPUNUPUQUBZUPUNUNUNUOUBZUNUCZUDZUDZUDZUDZVJUTUOVTUTURUOWAURUPUOWBUNUOUEZUDZUDZUDZUFZVJUTUQVTUTURUQWAUPUQUEZUDZUDZUFZVJUTUSVTURUSUEZUDZUFZUTVIUEZUFZABCDUGUDVSVLUHVJABUIUJUKVJVJVOXBABCDULUDUFVJVJVRXBABCDUMUDUF $.
$}
