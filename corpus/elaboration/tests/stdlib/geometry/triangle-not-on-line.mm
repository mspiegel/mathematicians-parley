$( tests/stdlib/geometry/triangle-not-on-line, elaborated from tests/stdlib/geometry.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/proved.mm $]

${
  tests.stdlib.geometry.triangle-not-on-line $p |- ( ( ( ( A e. CC /\ B e. CC ) /\ C e. CC ) /\ ( ( ( -. A = B /\ -. B = C ) /\ -. A = C ) /\ -. ( ( C - A ) / ( B - A ) ) e. RR ) ) -> -. ( B = C \/ ( ( A - B ) / ( C - B ) ) e. RR ) ) $=
    ( cc wcel wa wceq wn cmin co cdiv cr wo simpl id syl simpr jca wne simpld wb df-ne a1i bicomd mpbid simprd gtrinot ) ADEZBDEZFZCDEZFZABGZHZBCGZHZFZACGZHZFZCAIJZBAIJZKJZLEZHZFZFZVGUOABIJCBIJKJLEMHVGULVFVGUJUKVGUHUIVGULUHULVFNZULUJUHUJUKNZUJUHUHUHUINUHOPPPVGULUIVHULUJUIVIUHUIQPPRVGULUKVHUJUKQPRVGUTVEVGUQUSVGUNUPVGABSZUNVGUNVJVGUNUPVGUQUSVGUTVEULVFQZTZTZTVGVJUNVJUNUAZVGABUBZUCZUDUEVPUEVGBCSZUPVGUPVQVGUNUPVMUFVGVQUPVQUPUAZVGBCUBZUCZUDUEVTUERVGACSZUSVGUSWAVGUQUSVLUFVGWAUSWAUSUAZVGACUBZUCZUDUEWDUERVGUTVEVKUFRRABCUGP $.
$}
