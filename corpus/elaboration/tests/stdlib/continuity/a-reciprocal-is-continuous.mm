$( tests/stdlib/continuity/a-reciprocal-is-continuous, elaborated from tests/stdlib/continuity.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/continuity/continuous-reciprocal.mm $]

${
  $d c j k m p x y $.
  $d A c j k m p x y $.
  $d B c j k m p x y $.
  $d C c j k m p x y $.
  tests.stdlib.continuity.a-reciprocal-is-continuous $p |- ( ( ( ( ( ( A e. ~P RR /\ B : A --> RR ) /\ C : A --> RR ) /\ ( A C_ dom B /\ A. c e. A A. k e. RR ( 0 < k -> E. m e. RR ( 0 < m /\ A. x e. A ( ( abs ` ( x - c ) ) < m -> ( abs ` ( ( B ` x ) - ( B ` c ) ) ) < k ) ) ) ) ) /\ A. y e. A -. ( B ` y ) = 0 ) /\ A. y e. A ( C ` y ) = ( 1 / ( B ` y ) ) ) -> ( A C_ dom C /\ A. c e. A A. k e. RR ( 0 < k -> E. m e. RR ( 0 < m /\ A. x e. A ( ( abs ` ( x - c ) ) < m -> ( abs ` ( ( C ` x ) - ( C ` c ) ) ) < k ) ) ) ) ) $=
    ( cr cpw wcel wf wa cdm wss cc0 cv clt wbr cmin co cabs cfv wi wral wrex wceq wn c1 cdiv vj simpl id syl simpr jca wb vp fveq2d eqeq1d notbid cbvralvw bitr4i a1i mpbid oveq2d eqeq12d stdlib.continuity.continuous-reciprocal ) CIJZKZCIDLZMZCIELZMZCDNZOZPFQZRSZPGQZRSZAQZHQZTUAZUBUCZVSRSZWADUCZWBDUCZTUAZUBUCZVQRSZUDZACUEZMZGIUFZUDZFIUEZHCUEZMZMZBQZDUCZPUGZUHZBCUEZMZWTEUCZUIXAUJUAZUGZBCUEZMZWSUKQZDUCZPUGZUHZUKCUEZMZXKEUCZUIXLUJUAZUGZUKCUEZMCENOVRVTWEWAEUCWBEUCTUAUBUCVQRSUDACUEMGIUFUDFIUEHCUEMXJXPXTXJWSXOXJVNWRXJVLVMXJVJVKXJXEVJXEXIULZXEWSVJWSXDULZWSVNVJVNWRULZVNVLVJVLVMULZVLVJVJVJVKULVJUMUNUNUNUNUNXJXEVKYAXEWSVKYBWSVNVKYCVNVLVKYDVJVKUOUNUNUNUNUPXJXEVMYAXEWSVMYBWSVNVMYCVLVMUOUNUNUNUPXJXEWRYAXEWSWRYBVNWRUOUNUNUPXJXDXOXJXEXDYAWSXDUOUNXDXOUQXJXDURQZDUCZPUGZUHZURCUEXOXCYHBURCWTYEUGZXBYGYIXAYFPYIWTYEDYIUMZUSZUTVAVBXNYHUKURCXKYEUGZXMYGYLXLYFPYLXKYEDYLUMZUSZUTVAVBVCVDVEUPXJXIXTXEXIUOXIXTUQXJXIYEEUCZUIYFUJUAZUGZURCUEXTXHYQBURCYIXFYOXGYPYIWTYEEYJUSYIXAYFUIUJYKVFVGVBXSYQUKURCYLXQYOXRYPYLXKYEEYMUSYLXLYFUIUJYNVFVGVBVCVDVEUPACDEUKFGHVHUN $.
$}
