$( tests/stdlib/geometry/angle-measure, elaborated from tests/stdlib/geometry.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/proved.mm $]

${
  tests.stdlib.geometry.angle-measure $p |- ( ( ( ( A e. CC /\ B e. CC ) /\ C e. CC ) /\ ( ( ( -. A = B /\ -. B = C ) /\ -. A = C ) /\ -. ( ( C - A ) / ( B - A ) ) e. RR ) ) -> ( ( ( 0 x. _pi ) / ; ; 1 8 0 ) < ( abs ` ( ( A - B ) ang ( C - B ) ) ) /\ ( abs ` ( ( A - B ) ang ( C - B ) ) ) < ( ( ; ; 1 8 0 x. _pi ) / ; ; 1 8 0 ) ) ) $=
    ( cc wcel wa wceq wn cmin co cdiv cr cc0 cpi cmul c1 c8 cdc cang cabs cfv clt wbr simpl id syl simpr jca wne simpld wb df-ne a1i bicomd mpbid simprd gangmeas ) ADEZBDEZFZCDEZFZABGZHZBCGZHZFZACGZHZFZCAIJZBAIJZKJZLEZHZFZFZMNOJZPQRZMRZKJZABIJZCBIJZSJZTUAZUBUCZWEVTNOJZVTKJZUBUCZVQWFWIVQVQWFWIFZVQVBVPVQUTVAVQURUSVQVBURVBVPUDZVBUTURUTVAUDZUTURURURUSUDZURUEZUFZUFZUFZVQVBUSWKVBUTUSWLURUSUGZUFZUFZUHZVQVBVAWKUTVAUGZUFZUHZVQVJVOVQVGVIVQVDVFVQABUIZVDVQVDXEVQVDVFVQVGVIVQVJVOVBVPUGZUJZUJZUJZVQXEVDXEVDUKZVQABULZUMZUNZUOZXLUOZVQBCUIZVFVQVFXPVQVDVFXHUPZVQXPVFXPVFUKZVQBCULZUMZUNZUOZXTUOZUHZVQACUIZVIVQVIYEVQVGVIXGUPZVQYEVIYEVIUKZVQACULZUMZUNZUOZYIUOZUHZVQVJVOXFUPZUHZUHZABCUQZUFZUJVQWFWIYRUPUH $.
$}
