$( tests/stdlib/sequences/equal-from-the-fourth-term, elaborated from tests/stdlib/sequences.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/sequences/limit-of-equal-terms.mm $]

${
  $d j k m n p q $.
  $d A j k m n p q $.
  $d B j k m n p q $.
  tests.stdlib.sequences.equal-from-the-fourth-term $p |- ( ( ( ( A : NN --> RR /\ B : NN --> RR ) /\ A. j e. NN ( 4 <_ j -> ( A ` j ) = ( B ` j ) ) ) /\ A. k e. RR ( 0 < k -> E. m e. NN A. n e. NN ( m <_ n -> ( abs ` ( ( A ` n ) - 9 ) ) < k ) ) ) -> A. k e. RR ( 0 < k -> E. m e. NN A. n e. NN ( m <_ n -> ( abs ` ( ( B ` n ) - 9 ) ) < k ) ) ) $=
    ( cn cr wf wa c4 cv cle wbr cfv wceq wi wral cc0 clt c9 cmin co cabs wrex wcel vp simpl id syl simpr jca 9re a1i 4nn wb vq breq2d fveq2d eqeq12d imbi12d cbvralvw bitr4i mpbid stdlib.sequences.limit-of-equal-terms ) GHAIZGHBIZJZKCLZMNZVIAOZVIBOZPZQZCGRZJZSDLZTNZELZFLZMNZVTAOZUAUBUCZUDOZVQTNZQZFGRZEGUEZQZDHRZJZVHUAHUFZJZKGUFZJZKUGLZMNZWPAOZWPBOZPZQZUGGRZJZWJJVRWAVTBOUAUBUCUDOVQTNQFGREGUEQDHRWKXCWJWKWOXBWKWMWNWKVHWLWKVFVGWKVPVFVPWJUHZVPVHVFVHVOUHZVHVFVFVFVGUHVFUIUJUJUJWKVPVGXDVPVHVGXEVFVGUKUJUJULWLWKUMUNULWNWKUOUNULWKVOXBWKVPVOXDVHVOUKUJVOXBUPWKVOKUQLZMNZXFAOZXFBOZPZQZUQGRXBVNXKCUQGVIXFPZVJXGVMXJXLVIXFKMXLUIZURXLVKXHVLXIXLVIXFAXMUSXLVIXFBXMUSUTVAVBXAXKUGUQGWPXFPZWQXGWTXJXNWPXFKMXNUIZURXNWRXHWSXIXNWPXFAXOUSXNWPXFBXOUSUTVAVBVCUNVDULVPWJUKULABUAKUGDEFVEUJ $.
$}
