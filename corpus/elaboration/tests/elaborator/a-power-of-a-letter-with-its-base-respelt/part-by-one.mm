$( tests/elaborator/a-power-of-a-letter-with-its-base-respelt/part-by-one, elaborated from tests/elaborator/a-power-of-a-letter-with-its-base-respelt.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.elaborator.a-power-of-a-letter-with-its-base-respelt.part-by-one $p |- ( ( ( A e. RR /\ B e. RR ) /\ C e. NN0 ) -> ( 2 x. ( ( ( A x. 1 ) + 0 ) ^ C ) ) = ( ( A ^ C ) x. 2 ) ) $=
    ( cr wcel wa cn0 c2 c1 cmul co cc0 caddc cexp wceq 2cn mulridi a1i eqcomd cc simpl id syl recn simpr expcld exp1 1nn0 mullid eqtrd oveq12d ax-1cn jca mul4 mullidi mulrid eqtr4d oveq1d addrid oveq2d eqeq1d mpbird ) ADEZBDEZFZCGEZFZHAIJKZLMKZCNKZJKZACNKZHJKZOHVLJKZVMOVGVNHVLINKZJKZVMVGVNHIJKZIVOJKZJKZVPVGHVQVLVRJVGVQHVQHOZVGHPQZRZSZVGVLVOVRVGVOVLVGVLTEZVOVLOZVGACVGVCATEZVGVEVCVEVFUAZVEVCVCVCVDUAZVCUBZUCZUCZAUDZUCZVEVFUEZUFZVLUGZUCZSZVGVRVOVGVOTEZVRVOOZVGVLIWOIGEZVGUHRZUFZVOUIZUCZSZUJZUKVGVSVSVPVGHTEZITEZFZXIWSFZFVSVSOVGXJXKVGXHXIXHVGPRZXIVGULRZUMZVGXIWSXMXCUMZUMHIIVOUNUCVGVQHVRVOJWBXEUKUJUJVGVMVRVQJKZVPVGVLVRHVQJXGWCUKVGXPIHJKZVOIJKZJKZVPVGXKXJFXPXSOVGXKXJXOXNUMIVOHIUNUCVGXQHXRVOJXQHOVGHPUORVGWSXRVOOXCVOUPUCUKUJUJUQVGVKVNVMVGVJVLHJVGVIACNVGVIALMKZAVGVHALMVGWFVHAOWMAUPUCURVGWFXTAOWMAUSUCUJURUTVAVB $.
$}
