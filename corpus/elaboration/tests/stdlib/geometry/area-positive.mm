$( tests/stdlib/geometry/area-positive, elaborated from tests/stdlib/geometry.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/proved.mm $]

${
  tests.stdlib.geometry.area-positive $p |- ( ( ( ( A e. CC /\ B e. CC ) /\ C e. CC ) /\ ( ( ( -. A = B /\ -. B = C ) /\ -. A = C ) /\ -. ( ( C - A ) / ( B - A ) ) e. RR ) ) -> 0 < ( ( ( 1 / 2 ) x. ( ( abs ` ( B - C ) ) x. ( abs ` ( A - C ) ) ) ) x. ( abs ` ( sin ` ( ( B - C ) ang ( A - C ) ) ) ) ) ) $=
    ( cc wcel wa wceq wn cmin co cdiv cr cc0 c1 c2 cabs cfv cmul cang csin clt wbr wne simpr simpld wb df-ne a1i bicomd mpbid simprd jca w3a wi simpl id syl 3jca gareapos mpd ) ADEZBDEZFZCDEZFZABGZHZBCGZHZFZACGZHZFZCAIJZBAIJZKJZLEZHZFZFZVSMNOKJZBCIJZPQZACIJZPQZRJZRJZWBWDSJZTQZPQZRJZUAUBZVTVMVRVTVJVLVTVGVIVTABUCZVGVTVGWMVTVGVIVTVJVLVTVMVRVEVSUDZUEZUEZUEVTWMVGWMVGUFZVTABUGZUHZUIUJWSUJVTBCUCZVIVTVIWTVTVGVIWPUKVTWTVIWTVIUFZVTBCUGZUHZUIUJXCUJULVTACUCZVLVTVLXDVTVJVLWOUKVTXDVLXDVLUFZVTACUGZUHZUIUJXGUJULVTVMVRWNUKULVTVAVBVDUMVSWLUNVTVAVBVDVTVEVAVEVSUOZVEVCVAVCVDUOZVCVAVAVAVBUOVAUPUQUQUQVTVEVBXHVEVCVBXIVAVBUDUQUQVTVEVDXHVCVDUDUQURABCUSUQUT $.
$}
