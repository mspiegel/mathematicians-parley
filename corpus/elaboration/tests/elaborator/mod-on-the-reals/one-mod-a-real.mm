$( tests/elaborator/mod-on-the-reals/one-mod-a-real, elaborated from tests/elaborator/mod-on-the-reals.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/proved.mm $]

${
  tests.elaborator.mod-on-the-reals.one-mod-a-real $p |- ( ( A e. RR /\ 1 < A ) -> ( 1 mod A ) = 1 ) $=
    ( cr wcel c1 clt wbr wa cc0 cle cmo co wceq 1re a1i simpl id syl jca eqidd 0re eqeltrd cmin 0lt1 oveq12d cmul caddc cneg cc ax-1cn mulridi eqcomd mulcld 0cn negsub syl2anc mulm1 oveq2d eqtrd negcld mulrid oveq1d mul01 addrid eqtr4d breqtrrd posdifd mpbird ltled simpr gmodid ) ABCZDAEFZGZDBCZVKGZHDIFZVLGZGDAJKDLVMVOVQVMVNVKVNVMMNZVMVKVKVKVLOVKPQRVMVPVLVMHDVMHHBVMHSZHBCZVMTNZUAZVMDDBVMDSZVRUAZVMHDEFZHDHUBKZEFVMHDWFEWEVMUCNVMWFWFDVMDDHHUBWCVSUDVMWFDDUEKZDVMWFWGHUFKZWGVMWFDHUGZUFKZWHVMWJWFVMDUHCZHUHCZWJWFLVMDWGUHVMWGDWGDLZVMDUIUJZNZUKZVMDDWKVMUINZWQULZUAVMHHUHVSWLVMUMNZUAZDHUNUOUKVMDWGWIHUFWPVMWIDUGZDUEKZHUEKZHVMWIXAHUEKZXCVMWIXDXDVMXDWIVMWLXDWILWTHUPQUKVMHHXAUEVSUQURVMXAXBHUEVMXBXAVMXAUHCXBXALVMDWQUSZXAUTQUKVAURVMXBUHCXCHLVMXADXEWQULXBVBQURUDURVMWGUHCWHWGLWRWGVCQURWPVDURVEVMHDWBWDVFVGVHVKVLVIRRDAVJQ $.
$}
