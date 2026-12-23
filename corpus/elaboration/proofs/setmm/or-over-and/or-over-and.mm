$( proofs/setmm/or-over-and/or-over-and, elaborated from proofs/setmm/or-over-and.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  proofs.setmm.or-over-and.or-over-and $p |- ( ( ( A e. RR /\ B e. RR ) /\ C e. RR ) -> ( ( A = 0 \/ ( B = 0 /\ C = 0 ) ) <-> ( ( A = 0 \/ B = 0 ) /\ ( A = 0 \/ C = 0 ) ) ) ) $=
    ( cr wcel wa cc0 wceq wo simpr orc syl jca simpl olc mpjaodan wn simpld wi wne wb df-ne a1i bicomd mpbid orel1 mpd simprd exmid impbida ) ADEZBDEZFZCDEZFZAGHZBGHZCGHZFZIZUPUQIZUPURIZFZUOUTFZUPVCUSVDUPFZVAVBVEUPVAVDUPJZUPUQKLVEUPVBVFUPURKLMVDUSFZVAVBVGUQVAVGUSUQVDUSJZUQURNLUQUPOLVGURVBVGUSURVHUQURJLURUPOLMUOUTJPUOVCFZUPUTUPQZVIUPFUPUTVIUPJUPUSKLVIVJFZUSUTVKUQURVKVAUQVKVIVAVIVJNZVIVAVBUOVCJZRLVKVJVAUQSVKAGTZVJVKVJVNVIVJJZVKVNVJVNVJUAZVKAGUBZUCZUDZUEZVRUEZUPUQUFLUGVKVBURVKVIVBVLVIVAVBVMUHLVKVJVBURSWAUPURUFLUGMUSUPOLUPVJIVIUPUIUCPUJ $.
$}
