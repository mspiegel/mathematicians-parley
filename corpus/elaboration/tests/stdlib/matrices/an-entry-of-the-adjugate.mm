$( tests/stdlib/matrices/an-entry-of-the-adjugate, elaborated from tests/stdlib/matrices.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/proved.mm $]

${
  tests.stdlib.matrices.an-entry-of-the-adjugate $p |- ( ( ( ( ( A e. NN /\ B e. ( CC ^m ( ( 1 ... A ) X. ( 1 ... A ) ) ) ) /\ C e. ( 1 ... A ) ) /\ D e. ( 1 ... A ) ) /\ 2 <_ A ) -> ( C ( ( ( 1 ... A ) maAdju CCfld ) ` B ) D ) = ( ( -u 1 ^ ( C + D ) ) x. ( ( ( 1 ... ( A - 1 ) ) maDet CCfld ) ` ( D ( subMat1 ` B ) C ) ) ) ) $=
    ( cn wcel cc c1 cfz co cxp cmap wa c2 cle wbr simpl id syl simpr gmcadjent ) AEFZBGHAIJZUCKZLJZFZMZCUCFZMZDUCFZMZNAOPZMZBCDAUMUKUBUKULQZUKUIUBUIUJQZUIUGUBUGUHQZUGUBUBUBUFQUBRSSSSUMUKUFUNUKUIUFUOUIUGUFUPUBUFTSSSUMUKUHUNUKUIUHUOUGUHTSSUMUKUJUNUIUJTSUA $.
$}
