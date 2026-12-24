$( tests/elaborator/a-power-of-a-letter-with-its-base-respelt/power-of-one-times, elaborated from tests/elaborator/a-power-of-a-letter-with-its-base-respelt.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.elaborator.a-power-of-a-letter-with-its-base-respelt.power-of-one-times $p |- ( ( ( A e. RR /\ B e. RR ) /\ C e. NN0 ) -> ( 2 x. ( ( 1 x. A ) ^ C ) ) = ( ( A ^ C ) + ( A ^ C ) ) ) $=
    ( cr wcel wa cn0 c2 c1 cmul co cexp caddc wceq 2cn mulridi a1i eqcomd cc simpl id syl recn simpr expcld exp1 1nn0 mullid eqtrd oveq12d ax-1cn jca mul4 eqidd adddir syl3anc 1p1e2 oveq1d eqtr4d oveq2d eqeq1d mpbird ) ADEZBDEZFZCGEZFZHIAJKZCLKZJKZACLKZVKMKZNHVKJKZVLNVGVMHVKILKZJKZVLVGVMHIJKZIVNJKZJKZVOVGHVPVKVQJVGVPHVPHNZVGHOPZQZRVGVKVNVQVGVNVKVGVKSEZVNVKNZVGACVGVCASEZVGVEVCVEVFTZVEVCVCVCVDTZVCUAZUBZUBZAUCZUBZVEVFUDZUEZVKUFZUBZRZVGVQVNVGVNSEZVQVNNZVGVKIWMIGEZVGUGQZUEZVNUHZUBZRZUIZUJVGVRVRVOVGHSEZISEZFZXGWQFZFVRVRNVGXHXIVGXFXGXFVGOQXGVGUKQZULVGXGWQXJXAULULHIIVNUMUBVGVPHVQVNJWAXCUJUIUIVGVLVQVQMKZVOVGVKVQVKVQMXEXEUJVGXKXKVOVGXKUNVGXKIIMKZVNJKZVOVGXMXKVGXGXGWQXMXKNXJXJXAIIVNUOUPRVGXLHVNJXLHNVGUQQURUIUIUIUSVGVJVMVLVGVIVKHJVGVHACLVGWDVHANWKAUHUBURUTVAVB $.
$}
