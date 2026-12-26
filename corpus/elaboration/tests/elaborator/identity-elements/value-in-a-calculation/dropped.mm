$( tests/elaborator/identity-elements/value-in-a-calculation/dropped, elaborated from tests/elaborator/identity-elements/value-in-a-calculation.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/proved.mm $]

${
  $d j k m y $.
  $d A j k m y $.
  $d B j k m y $.
  $d C j k m y $.
  tests.elaborator.identity-elements.value-in-a-calculation.dropped $p |- ( ( ( A e. RR /\ B e. RR ) /\ C e. ( A [,] B ) ) -> ( 1 + ( ( y e. ( A [,] B ) |-> ( ( 2 x. y ) + 0 ) ) ` C ) ) = ( 1 + ( 2 x. C ) ) ) $=
    ( cr wcel wa cicc co vk cv vm c2 cmul cc0 caddc cmpt wceq wex c1 cfv cvv ovex a1i mptexg syl elisset simpr fveq1d oveq2d eqid id oveq1d simpl fvmptd3 eqtrd cc 2cn geliccre syl3anc recn mulcld addrid eqeq1d wb vj cbvmptv fveq1i oveq2i eqeq1i bitr4i bitrd mpbid ex exlimdv mpd ) BEFZCEFZGZDBCHIZFZGZJKZLVTMLKZNIZOPIZQZRZJSZTDAVTMAKZNIZOPIZQZUAZPIZTMDNIZPIZRZWBWGUBFZWIWBVTUBFZWSWTWBBCHUCUDLVTWFUBUEUFJWGUBUGUFWBWHWRJWBWHWRWBWHGZTDWCUAZPIZWQRZWRXAXCTWPOPIZPIZWQXAXCTDWGUAZPIZXFXAXBXGTPXADWCWGWBWHUHZUIZUJZXAXGXETPXALDWFXEVTWGUBWGUKWDDRZWEWPOPXLWDDMNXLULUJUMXAWBWAWBWHUNZVSWAUHZUFZXEUBFXAWPOPUCUDUOUJUPXAXEWPTPXAWPUQFXEWPRXAMDMUQFXAURUDXADEFZDUQFXAVQVRWAXPXAWBVQXMWBVSVQVSWAUNZVSVQVQVQVRUNVQULUFUFUFXAWBVRXMWBVSVRXQVQVRUHUFUFXOBCDUSUTDVAUFVBWPVCUFUJUPXAXDXHWQRZWRXAXCXHWQXKVDXRWRVEXAXRTDVFVTMVFKZNIZOPIZQZUAZPIZWQRWRXHYDWQXGYCTPDWGYBLVFVTWFYAWDXSRZWEXTOPYEWDXSMNYEULUJUMVGVHVIVJWOYDWQWNYCTPDWMYBAVFVTWLYAWJXSRZWKXTOPYFWJXSMNYFULUJUMVGVHVIVJVKUDVLVMVNVOVP $.
$}
