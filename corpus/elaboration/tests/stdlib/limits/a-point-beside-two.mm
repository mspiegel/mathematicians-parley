$( tests/stdlib/limits/a-point-beside-two, elaborated from tests/stdlib/limits.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/limits/punctured-interval-point.mm $]

${
  tests.stdlib.limits.a-point-beside-two $p |- ( 0 < ( abs ` ( ( 2 + ( 1 / 2 ) ) - 2 ) ) /\ ( abs ` ( ( 2 + ( 1 / 2 ) ) - 2 ) ) < 1 ) $=
    ( cc0 c2 c1 cdiv co caddc cmin cabs cfv clt wbr wa wtru cr wcel 2re a1i 1re jca 0lt1 eqidd oveq12d cmul cneg cc wceq ax-1cn mulridi eqcomd mulcld eqeltrd 0cn negsub syl2anc mulm1 syl oveq2d eqtrd negcld mulrid oveq1d mul01 addrid eqtr4d breqtrrd 0re posdifd mpbird stdlib.limits.punctured-interval-point mptru ) ABCBDEZFEZBGEZHIZJKZVNCJKZLZMBNOZCNOZLZACJKZLVQMVTWAMVRVSVRMPQVSMRQZSMWAACAGEZJKMACWCJWAMTQMWCWCCMCCAAGMCUAZMAUAZUBMWCCCUCEZCMWCWFAFEZWFMWCCAUDZFEZWGMWIWCMCUEOZAUEOZWIWCUFMCWFUEMWFCWFCUFZMCUGUHZQZUIZMCCWJMUGQZWPUJZUKMAAUEWEWKMULQZUKZCAUMUNUIMCWFWHAFWOMWHCUDZCUCEZAUCEZAMWHWTAUCEZXBMWHXCXCMXCWHMWKXCWHUFWSAUOUPUIMAAWTUCWEUQURMWTXAAUCMXAWTMWTUEOXAWTUFMCWPUSZWTUTUPUIVAURMXAUEOXBAUFMWTCXDWPUJXAVBUPURUBURMWFUEOWGWFUFWQWFVCUPURWOVDURVEMACMAANWEANOMVFQUKMCCNWDWBUKVGVHSBCVIUPVJ $.
$}
