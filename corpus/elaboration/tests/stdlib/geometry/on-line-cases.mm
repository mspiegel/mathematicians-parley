$( tests/stdlib/geometry/on-line-cases, elaborated from tests/stdlib/geometry.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/proved.mm $]

${
  tests.stdlib.geometry.on-line-cases $p |- ( ( ( ( ( A e. CC /\ B e. CC ) /\ C e. CC ) /\ -. B = C ) /\ ( B = C \/ ( ( A - B ) / ( C - B ) ) e. RR ) ) -> ( ( ( ( A = B \/ ( B =/= A /\ ( ( C - A ) / ( B - A ) ) e. RR /\ ( ( C - A ) / ( B - A ) ) < 0 ) ) \/ A = C ) \/ ( B =/= C /\ ( ( A - C ) / ( B - C ) ) e. RR /\ ( ( A - C ) / ( B - C ) ) < 0 ) ) \/ ( A =/= B /\ ( ( C - B ) / ( A - B ) ) e. RR /\ ( ( C - B ) / ( A - B ) ) < 0 ) ) ) $=
    ( cc wcel wa wceq wn cmin co cdiv cr wo wne cc0 clt wbr w3a simpr wi simpl syl wb df-ne a1i mpbird id 3jca gonline mpd ) ADEZBDEZFZCDEZFZBCGZHZFZUPABIJZCBIJZKJZLEZMZFZVCABGZBANZCAIJZBAIJZKJZLEZVIOPQZRZMZACGZMZBCNZACIJZBCIJZKJZLEZVSOPQZRZMZABNZUTUSKJZLEZWEOPQZRZMZURVCSVDVPVCWITZVDVPUQVDURUQURVCUAZUOUQSUBVPUQUCVDBCUDUEUFVDUKULUNRVPWJTVDUKULUNVDURUKWKURUOUKUOUQUAZUOUMUKUMUNUAZUMUKUKUKULUAUKUGUBUBUBUBVDURULWKURUOULWLUOUMULWMUKULSUBUBUBVDURUNWKURUOUNWLUMUNSUBUBUHABCUIUBUJUJ $.
$}
