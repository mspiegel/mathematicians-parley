$( proofs/euclid/greater-side-greater-angle/greater-side-greater-angle, elaborated from proofs/euclid/greater-side-greater-angle.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/proved.mm $]
$[ stdlib/geometry/greater-side-greater-angle.mm $]

${
  proofs.euclid.greater-side-greater-angle.greater-side-greater-angle $p |- ( ( ( ( ( A e. CC /\ B e. CC ) /\ C e. CC ) /\ ( ( ( -. A = B /\ -. B = C ) /\ -. A = C ) /\ -. ( ( C - A ) / ( B - A ) ) e. RR ) ) /\ ( abs ` ( C - B ) ) < ( abs ` ( C - A ) ) ) -> ( abs ` ( ( C - A ) ang ( B - A ) ) ) < ( abs ` ( ( C - B ) ang ( A - B ) ) ) ) $=
    ( cc wcel wa wceq wn cmin co cdiv cr cabs cfv clt wbr cang simpl simpr syl jca id w3a wi 3jca gtriswap mpd gtrirotate stdlib.geometry.greater-side-greater-angle ) ADEZBDEZFZCDEZFZABGZHZBCGZHZFZACGZHZFZCAIJZBAIJZKJZLEZHZFZFZCBIJZMNZVCMNZOPZFZUMUKFZUJFZCBGZHZBAGZHZFZCAGZHZFZACIJZBCIJZKJZLEZHZFZFZVMFVCVDQJMNVJABIJQJMNOPVNWKVMVNVPWJVNVOUJVNUMUKVNVIUMVIVMRZVIUNUMUNVHRZULUMSZTZTZVNVIUKWLVIUNUKWMUNULUKULUMRZUJUKSZTZTZTZUAVNVIUJWLVIUNUJWMUNULUJWQULUJUJUJUKRZUJUBZTZTZTZTZUAVNVAVRFZUPFZVDVCKJZLEZHZFZWJVNVHXMVNVIVHWLUNVHSTVNUJUKUMUCVHXMUDVNUJUKUMXGXAWPUEABCUFTUGVNUJUMUKUCXMWJUDVNUJUMUKXGWPXAUEACBUHTUGUAVIVMSUACBAUIT $.
$}
