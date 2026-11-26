$( tests/elaborator/a-telescoping-sum-read-upward/a-telescoping-sum-read-upward, elaborated from tests/elaborator/a-telescoping-sum-read-upward.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/definitions.mm $]

${
  $d j k n $.
  $d A j k n $.
  tests.elaborator.a-telescoping-sum-read-upward.a-telescoping-sum-read-upward $p |- ( A e. NN0 -> sum_ n e. ( 0 ... A ) ( ( ( n + 1 ) ^ 2 ) - ( n ^ 2 ) ) = ( ( ( A + 1 ) ^ 2 ) - ( 0 ^ 2 ) ) ) $=
    ( cn0 wcel cc0 cfz co vk cv c1 caddc c2 cexp cmin csu wceq vj id oveq1d cz nn0z syl cuz cfv 1nn0 a1i nn0addcld elnn0uz sylib wa cc simpr elfznn0 nn0cn 2nn0 expcld telfsum2 wb oveq12d cbvsumv eqeq1i bitri mpbid ) ACDZEAFGZHIZJKGZLMGZVFLMGZNGZHOZAJKGZLMGZELMGZNGZPZVEBIZJKGZLMGZVQLMGZNGZBOZVOPZVDQIZLMGZVIVHVNHQVMEAWDVFPZWDVFLMWFRSWDVGPZWDVGLMWGRSWDEPZWDELMWHRSWDVLPZWDVLLMWIRSVDVDATDVDRZAUAUBVDVLCDVLEUCUDDVDAJWJJCDVDUEUFUGVLUHUIVDWDEVLFGZDZUJZWDLWMWDCDZWDUKDWMWLWNVDWLULWDVLUMUBWDUNUBLCDWMUOUFUPUQVPWCURVDVPVEWDJKGZLMGZWENGZQOZVOPWCVKWRVOVEVJWQHQVFWDPZVHWPVIWENWSVGWOLMWSVFWDJKWSRZSSWSVFWDLMWTSUSUTVAWRWBVOVEWQWAQBWDVQPZWPVSWEVTNXAWOVRLMXAWDVQJKXARZSSXAWDVQLMXBSUSUTVAVBUFVC $.
$}
