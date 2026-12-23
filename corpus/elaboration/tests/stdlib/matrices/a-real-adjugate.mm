$( tests/stdlib/matrices/a-real-adjugate, elaborated from tests/stdlib/matrices.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/proved.mm $]

${
  tests.stdlib.matrices.a-real-adjugate $p |- ( ( ( ( ( A e. NN /\ B e. ( RR ^m ( ( 1 ... A ) X. ( 1 ... A ) ) ) ) /\ C e. ( 1 ... A ) ) /\ D e. ( 1 ... A ) ) /\ 2 <_ A ) -> ( C ( ( ( 1 ... A ) maAdju CCfld ) ` B ) D ) = ( ( -u 1 ^ ( C + D ) ) x. ( ( ( 1 ... ( A - 1 ) ) maDet CCfld ) ` ( D ( subMat1 ` B ) C ) ) ) ) $=
    ( cn wcel cr c1 cfz co cxp cmap wa c2 cle wbr simpl id syl cc wss gmrcmapss a1i simpr sseldd gmcadjent ) AEFZBGHAIJZUHKZLJZFZMZCUHFZMZDUHFZMZNAOPZMZBCDAURUPUGUPUQQZUPUNUGUNUOQZUNULUGULUMQZULUGUGUGUKQUGRSSSSURUJTUILJZBUJVBUAURUIUBUCURUPUKUSUPUNUKUTUNULUKVAUGUKUDSSSUEURUPUMUSUPUNUMUTULUMUDSSURUPUOUSUNUOUDSUF $.
$}
