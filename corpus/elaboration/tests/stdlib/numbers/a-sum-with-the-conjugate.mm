$( tests/stdlib/numbers/a-sum-with-the-conjugate, elaborated from tests/stdlib/numbers.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/numbers/sum-with-conjugate-real.mm $]

${
  tests.stdlib.numbers.a-sum-with-the-conjugate $p |- ( A e. CC -> ( A + ( * ` A ) ) e. RR ) $=
    ( cc wcel ccj cfv caddc co cr id stdlib.numbers.sum-with-conjugate-real syl ) ABCZLAADEFGHCLIAJK $.
$}
