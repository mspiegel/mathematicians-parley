$( tests/notations/negatives/minus-times-minus, elaborated from tests/notations/negatives.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.notations.negatives.minus-times-minus $p |- ( -u 1 x. -u 1 ) = 1 $=
    ( c1 cneg cmul co wceq wtru cc wcel ax-1cn mulridi a1i eqcomd mulcld eqeltrd mulm1 syl oveq2d eqtrd negcld mulrid oveq1d wa jca mul4 mulneg1 syl2anc negeqd oveq12d mul2neg eqtr4d mptru ) ABZULCDZAEFUMAACDZAFUMULACDZUOCDZUNFULUOULUOCFULUOUNCDZUOFULULUNCDZUQFULUOURFUOULFAGHZUOULEZFAUNGFUNAUNAEZFAIJZKZLZFAAUSFIKZVEMZNZAOZPZLZFAUNULCVDQZRZFULUOUNCFUOULFULGHZUTFAVESZULTZPZLZUAZRZFUQUQUOFVMUSUBZUSUSUBZUBZUQUQEZFVTWAFVMUSVNVEUCZFUSUSVEVEUCZUCZULAAAUDZPZFUOULUNACFUOUNBZULFUSUSUOWIEZVEVEAAUEZUFZFUNAVCUGZRZFUSVAVEATZPZUHZRZRZWSUHFUPUMUNCDZUNFVTVTUBUPWTEFVTVTWDWDUCULAULAUDPFUMAUNACFUMUNAFUSUSUMUNEVEVEAAUIUFVCRWPUHRRVDUJUK $.
$}
