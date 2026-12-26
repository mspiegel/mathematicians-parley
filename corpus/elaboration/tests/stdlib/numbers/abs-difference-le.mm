$( tests/stdlib/numbers/abs-difference-le, elaborated from tests/stdlib/numbers.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.stdlib.numbers.abs-difference-le $p |- ( ( ( A e. RR /\ B e. RR ) /\ C e. RR ) -> ( ( abs ` ( A - B ) ) <_ C <-> ( ( B - C ) <_ A /\ A <_ ( B + C ) ) ) ) $=
    ( cr wcel wa w3a cmin co cabs cfv cle wbr caddc wb simpl id syl simpr 3jca absdifle ) ADEZBDEZFZCDEZFZUBUCUEGABHIJKCLMBCHIALMABCNILMFOUFUBUCUEUFUDUBUDUEPZUDUBUBUBUCPUBQRRUFUDUCUGUBUCSRUDUESTABCUAR $.
$}
