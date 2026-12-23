$( tests/stdlib/numbers/power-exponent-le, elaborated from tests/stdlib/numbers.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/proved.mm $]

${
  tests.stdlib.numbers.power-exponent-le $p |- ( ( ( ( ( A e. RR /\ B e. NN0 ) /\ C e. NN0 ) /\ 1 <_ A ) /\ B <_ C ) -> ( A ^ B ) <_ ( A ^ C ) ) $=
    ( cr wcel cn0 wa c1 cle wbr simpl id syl simpr gleexp2 ) ADEZBFEZGZCFEZGZHAIJZGZBCIJZGZABCUDUBPUBUCKZUBTPTUAKZTRPRSKZRPPPQKPLMMMMUDUBQUEUBTQUFTRQUGPQNMMMUDUBSUEUBTSUFRSNMMUDUBUAUETUANMUBUCNO $.
$}
