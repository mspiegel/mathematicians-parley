$( tests/elaborator/identity-elements/value-in-a-chain/control, elaborated from tests/elaborator/identity-elements/value-in-a-chain.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/proved.mm $]

${
  $d k m $.
  $d A k m $.
  $d B k m $.
  $d C k m $.
  $d D k m $.
  tests.elaborator.identity-elements.value-in-a-chain.control $p |- ( ( ( ( ( ( A e. RR /\ B e. RR ) /\ C e. ( A [,] B ) ) /\ D e. RR ) /\ D < ( 2 x. C ) ) /\ ( 2 x. C ) <_ 1 ) -> D < 1 ) $=
    ( cr wcel wa cicc co c2 cmul clt wbr c1 cle vk cv vm cmpt wceq wex cvv ovex a1i mptexg syl elisset simpl simpr 2re id geliccre syl3anc remulcld 1re cfv eqid oveq2d fvmptd3 eqcomd breq2d fveq1d bicomd bitrd mpbid eqtrd breqtrd ltletrd ex exlimdv mpd ) AEFZBEFZGZCABHIZFZGZDEFZGZDJCKIZLMZGZVTNOMZGZPQZRVOJRQZKIZSZTZPUAZDNLMZWDWHUBFZWJWDVOUBFZWLWMWDABHUCUDRVOWGUBUEUFPWHUBUGUFWDWIWKPWDWIWKWDWIGZDVTNWNWDVRWDWIUHZWDWBVRWBWCUHZWBVSVRVSWAUHZVQVRUIUFUFUFWNJCJEFWNUJUDWNVLVMVPCEFWNWDVLWOWDWBVLWPWBVSVLWQVSVQVLVQVRUHZVQVNVLVNVPUHZVNVLVLVLVMUHVLUKUFUFUFUFUFUFWNWDVMWOWDWBVMWPWBVSVMWQVSVQVMWRVQVNVMWSVLVMUIUFUFUFUFUFWNWDVPWOWDWBVPWPWBVSVPWQVSVQVPWRVNVPUIZUFZUFZUFZUFZABCULUMUNNEFWNUOUDWNDCWEUPZVTLWNWADXELMZWNWDWAWOWDWBWAWPVSWAUIUFUFWNWADCWHUPZLMZXFWNVTXGDLWNXGVTWNRCWGVTVOWHUBWHUQZWFCTZWFCJKXJUKZURZXDVTUBFZWNJCKUCZUDZUSZUTVAWNXFXHWNXEXGDLWNCWEWHWDWIUIZVBZVAVCVDVEWNXEXGVTXRXPVFVGWNWDWCWOWBWCUIUFVHVIVJVK $.
$}
