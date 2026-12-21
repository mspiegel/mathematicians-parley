$( tests/stdlib/continuity/a-reciprocal-is-continuous, elaborated from tests/stdlib/continuity.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/continuity/continuous-reciprocal.mm $]

${
  $d c j k m p x y $.
  $d A c j k m p x y $.
  $d B c j k m p x y $.
  $d C c j k m p x y $.
  tests.stdlib.continuity.a-reciprocal-is-continuous $p |- ( ( ( ( ( ( A e. ~P RR /\ B : A --> RR ) /\ C : A --> RR ) /\ ( A C_ dom B /\ A. c e. A A. k e. RR ( 0 < k -> E. m e. RR ( 0 < m /\ A. x e. A ( ( abs ` ( x - c ) ) < m -> ( abs ` ( ( B ` x ) - ( B ` c ) ) ) < k ) ) ) ) ) /\ A. y e. A -. ( B ` y ) = 0 ) /\ A. y e. A ( C ` y ) = ( 1 / ( B ` y ) ) ) -> ( A C_ dom C /\ A. c e. A A. k e. RR ( 0 < k -> E. m e. RR ( 0 < m /\ A. x e. A ( ( abs ` ( x - c ) ) < m -> ( abs ` ( ( C ` x ) - ( C ` c ) ) ) < k ) ) ) ) ) $=
    ( cr cpw wcel wf wa cdm wss cc0 cv clt wbr cmin co cabs cfv wi wral wrex wceq wn c1 cdiv vj simpl id syl simpr jca wb vp fveq2d eqeq1d notbid cbvralvw bitri a1i mpbid oveq2d eqeq12d stdlib.continuity.continuous-reciprocal ) CIJZKZCIDLZMZCIELZMZCDNZOZPFQZRSZPGQZRSZAQZHQZTUAZUBUCZVSRSZWADUCZWBDUCZTUAZUBUCZVQRSZUDZACUEZMZGIUFZUDZFIUEZHCUEZMZMZBQZDUCZPUGZUHZBCUEZMZWTEUCZUIXAUJUAZUGZBCUEZMZWSUKQZDUCZPUGZUHZUKCUEZMZXKEUCZUIXLUJUAZUGZUKCUEZMCENOVRVTWEWAEUCWBEUCTUAUBUCVQRSUDACUEMGIUFUDFIUEHCUEMXJXPXTXJWSXOXJVNWRXJVLVMXJVJVKXJXEVJXEXIULZXEWSVJWSXDULZWSVNVJVNWRULZVNVLVJVLVMULZVLVJVJVJVKULVJUMUNUNUNUNUNXJXEVKYAXEWSVKYBWSVNVKYCVNVLVKYDVJVKUOUNUNUNUNUPXJXEVMYAXEWSVMYBWSVNVMYCVLVMUOUNUNUNUPXJXEWRYAXEWSWRYBVNWRUOUNUNUPXJXDXOXJXEXDYAWSXDUOUNXDXOUQXJXDURQZDUCZPUGZUHZURCUEXOXCYHBURCWTYEUGZXBYGYIXAYFPYIWTYEDYIUMZUSZUTVAVBYHXNURUKCYEXKUGZYGXMYLYFXLPYLYEXKDYLUMZUSZUTVAVBVCVDVEUPXJXIXTXEXIUOXIXTUQXJXIYEEUCZUIYFUJUAZUGZURCUEXTXHYQBURCYIXFYOXGYPYIWTYEEYJUSYIXAYFUIUJYKVFVGVBYQXSURUKCYLYOXQYPXRYLYEXKEYMUSYLYFXLUIUJYNVFVGVBVCVDVEUPACDEUKFGHVHUN $.
$}
