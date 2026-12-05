$( tests/notations/numbers/abs-three, elaborated from tests/notations/numbers.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/definitions.mm $]

${
  tests.notations.numbers.abs-three $p |- ( abs ` 3 ) = 3 $=
    ( c3 cabs cfv wceq wtru cr wcel cc0 cle wbr wa 3re a1i eqidd 0re eqeltrd clt cmin co 3pos oveq12d c1 cmul caddc cneg cc 3cn mulridi eqcomd ax-1cn mulcld 0cn negsub syl2anc mulm1 syl oveq2d eqtrd negcld mulrid oveq1d mul01 addrid eqtr4d breqtrrd posdifd mpbird ltled jca absid mptru ) ABCZADZEAFGZHAIJZKVMEVNVOVNELMZEHAEHHFEHNZHFGZEOMZPZEAAFEANZVPPZEHAQJZHAHRSZQJEHAWDQWCETMEWDWDAEAAHHRWAVQUAEWDAUBUCSZAEWDWEHUDSZWEEWDAHUEZUDSZWFEWHWDEAUFGZHUFGZWHWDDEAWEUFEWEAWEADZEAUGUHZMZUIZEAUBWIEUGMZUBUFGZEUJMZUKZPEHHUFVQWJEULMZPZAHUMUNUIEAWEWGHUDWNEWGUBUEZUBUCSZHUCSZHEWGXAHUCSZXCEWGXDXDEXDWGEWJXDWGDWTHUOUPUIEHHXAUCVQUQUREXAXBHUCEXBXAEXAUFGXBXADEUBWQUSZXAUTUPUIVAUREXBUFGXCHDEXAUBXEWQUKXBVBUPURUAUREWEUFGWFWEDWRWEVCUPURWNVDURVEEHAVTWBVFVGVHVIAVJUPVK $.
$}
