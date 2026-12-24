$( tests/stdlib/sequences/a-limit-above-a-late-bound, elaborated from tests/stdlib/sequences.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/sequences/limit-at-least.mm $]

${
  $d j k m n $.
  $d A j k m n $.
  $d B j k m n $.
  $d C j k m n $.
  $d D j k m n $.
  tests.stdlib.sequences.a-limit-above-a-late-bound $p |- ( ( ( ( ( ( A : NN --> RR /\ B e. RR ) /\ A. k e. RR ( 0 < k -> E. m e. NN A. n e. NN ( m <_ n -> ( abs ` ( ( A ` n ) - B ) ) < k ) ) ) /\ C e. RR ) /\ D e. NN ) /\ A. j e. NN ( D <_ j -> C <_ ( A ` j ) ) ) -> C <_ B ) $=
    ( cn cr wf wcel wa cc0 cv clt wbr cle cfv cmin co cabs wi wral wrex simpl id syl simpr jca stdlib.sequences.limit-at-least ) IJAKZBJLZMZNFOZPQZGOZHOZRQZURASZBTUAZUBSZUOPQZUCZHIUDZGIUEZUCZFJUDZMZCJLZMZDILZMZDEOZRQZCVNASZRQZUCZEIUDZMZVTCBRQVTVMVSVTVKVLVTVIVJVTUNVHVTULUMVTVMULVMVSUFZVMVKULVKVLUFZVKVIULVIVJUFZVIUNULUNVHUFZUNULULULUMUFULUGUHUHUHUHUHVTVMUMWAVMVKUMWBVKVIUMWCVIUNUMWDULUMUIUHUHUHUHUJVTVMVHWAVMVKVHWBVKVIVHWCUNVHUIUHUHUHUJVTVMVJWAVMVKVJWBVIVJUIUHUHUJVTVMVLWAVKVLUIUHUJVMVSUIUJABCDEFGHUKUH $.
$}
