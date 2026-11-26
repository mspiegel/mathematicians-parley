$( tests/elaborator/a-telescoping-sum-read-upward/a-telescoping-sum-of-bernoulli-values, elaborated from tests/elaborator/a-telescoping-sum-read-upward.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/definitions.mm $]

${
  $d j k n $.
  $d A j k n $.
  tests.elaborator.a-telescoping-sum-read-upward.a-telescoping-sum-of-bernoulli-values $p |- ( A e. NN0 -> sum_ n e. ( 0 ... A ) ( ( 2 BernPoly ( n + 1 ) ) - ( 2 BernPoly n ) ) = ( ( 2 BernPoly ( A + 1 ) ) - ( 2 BernPoly 0 ) ) ) $=
    ( cn0 wcel cc0 cfz co c2 vk cv c1 caddc cbp cmin csu wceq vj id oveq2d cz nn0z syl cuz cfv 1nn0 a1i nn0addcld elnn0uz sylib wa cc 2nn0 simpr elfznn0 nn0cn jca bpolycl telfsum2 wb oveq1d oveq12d cbvsumv eqeq1i bitri mpbid ) ACDZEAFGZHIJZKLGZMGZHVHMGZNGZIOZHAKLGZMGZHEMGZNGZPZVGHBJZKLGZMGZHVSMGZNGZBOZVQPZVFHQJZMGZVKVJVPIQVOEAWFVHPZWFVHHMWHRSWFVIPZWFVIHMWIRSWFEPZWFEHMWJRSWFVNPZWFVNHMWKRSVFVFATDVFRZAUAUBVFVNCDVNEUCUDDVFAKWLKCDVFUEUFUGVNUHUIVFWFEVNFGZDZUJZHCDZWFUKDZUJWGUKDWOWPWQWPWOULUFWOWFCDZWQWOWNWRVFWNUMWFVNUNUBWFUOUBUPHWFUQUBURVRWEUSVFVRVGHWFKLGZMGZWGNGZQOZVQPWEVMXBVQVGVLXAIQVHWFPZVJWTVKWGNXCVIWSHMXCVHWFKLXCRZUTSXCVHWFHMXDSVAVBVCXBWDVQVGXAWCQBWFVSPZWTWAWGWBNXEWSVTHMXEWFVSKLXERZUTSXEWFVSHMXFSVAVBVCVDUFVE $.
$}
