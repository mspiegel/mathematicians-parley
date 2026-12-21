$( tests/stdlib/limits/a-point-beside-two, elaborated from tests/stdlib/limits.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/limits/punctured-interval-point.mm $]

${
  tests.stdlib.limits.a-point-beside-two $p |- ( 0 < ( abs ` ( ( 2 + ( 1 / 2 ) ) - 2 ) ) /\ ( abs ` ( ( 2 + ( 1 / 2 ) ) - 2 ) ) < 1 ) $=
    ( cc0 c2 c1 cdiv co caddc cmin cabs cfv clt wbr wa wtru cr wcel 2re a1i 1re jca 0lt1 eqidd oveq12d cmul cneg cc wceq ax-1cn mulridi eqcomd mulcld eqeltrd 0cn negsub syl2anc mulm1 syl oveq2d eqtrd negcld mulrid oveq1d mul01 addrid eqtr4d breqtrrd 0re posdifd mpbird stdlib.limits.punctured-interval-point mptru ) ABCBDEZFEZBGEZHIZJKZVNCJKZLZMBNOZCNOZLZACJKZLVQMVTWAMVRVSVRMPQVSMRQZSMWAACAGEZJKMACWCJWAMTQMWCWCCMCCAAGMCUAZMAUAZUBMWCCCUCEZCMWCWFAFEZWFMWCCAUDZFEZWGMWIWCMCUEOZAUEOZWIWCUFMCWFUEMWFCWFCUFZMCUGUHZQZUIZMCCWJMUGQZWPUJZUKMAAUEWEWKMULQZUKZCAUMUNUIMCWFWHAFWOMWHCUDZCUCEZAUCEZAMWHWTAUCEZXBMWHXCXCMXCWHMWKXCWHUFWSAUOUPUIMAAWTUCWEUQURMWTXAAUCMXAWTMWTUEOXAWTUFMCWPUSZWTUTUPUIVAURMXAUEOXBAUFMWTCXDWPUJXAVBUPURUBURMWFUEOWGWFUFWQWFVCUPURWOVDURVEMACMAANWEANOMVFQUKMCCNWDWBUKVGVHSBCVIUPVJ $.
$}
