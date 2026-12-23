$( tests/elaborator/an-instance-without-its-zero/an-instance-without-its-zero, elaborated from tests/elaborator/an-instance-without-its-zero.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  $d A k $.
  tests.elaborator.an-instance-without-its-zero.an-instance-without-its-zero $p |- ( ( A : NN0 --> RR /\ A. k e. NN0 ( A ` ( k + 1 ) ) = ( ( A ` k ) + 2 ) ) -> ( A ` 1 ) = ( ( A ` 0 ) + 2 ) ) $=
    ( cn0 cr wf cv c1 caddc co cfv c2 wceq wral wa cc0 simpr wcel wi 0nn0 a1i id oveq1d fveq2d eqeq12d rspcv syl mpd cc ax-1cn addlid eqeq1d mpbid ) CDAEZBFZGHIZAJZUNAJZKHIZLZBCMZNZOGHIZAJZOAJZKHIZLZGAJZVELVAUTVFUMUTPVAOCQZUTVFRVHVASTUSVFBOCUNOLZUPVCURVEVIUOVBAVIUNOGHVIUAZUBUCVIUQVDKHVIUNOAVJUCUBUDUEUFUGVAVCVGVEVAVBGAVAGUHQZVBGLVKVAUITGUJUFUCUKUL $.
$}
