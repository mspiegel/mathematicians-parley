$( tests/elaborator/a-member-in-its-own-range/a-power-of-the-member-is-a-number, elaborated from tests/elaborator/a-member-in-its-own-range.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  $d A k $.
  tests.elaborator.a-member-in-its-own-range.a-power-of-the-member-is-a-number $p |- ( A e. NN0 -> A. k e. ( 0 ... A ) ( ( 2 ^ k ) x. k ) e. RR ) $=
    ( cn0 wcel c2 cv cexp co cmul cr cc0 cfz wa 2re a1i simpr elfznn0 syl reexpcld nn0re remulcld ralrimiva ) ACDZEBFZGHZUDIHJDBKALHZUCUDUFDZMZUEUDUHEUDEJDUHNOUHUGUDCDZUCUGPZUDAQZRZSUHUIUDJDULUDTRUAUB $.
$}
