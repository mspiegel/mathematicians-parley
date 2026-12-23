$( tests/stdlib/geometry/signed-angle-sum, elaborated from tests/stdlib/geometry.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/proved.mm $]

${
  tests.stdlib.geometry.signed-angle-sum $p |- ( ( ( ( ( ( A e. CC /\ B e. CC ) /\ C e. CC ) /\ -. A = B ) /\ -. B = C ) /\ -. A = C ) -> ( ( ( ( C - B ) ang ( A - B ) ) + ( ( A - C ) ang ( B - C ) ) ) + ( ( B - A ) ang ( C - A ) ) ) e. { -u _pi , _pi } ) $=
    ( cc wcel wa wceq wn w3a wne cmin co cang caddc cpi cneg cpr simpl id syl simpr 3jca wb df-ne a1i mpbird jca gang180 ) ADEZBDEZFZCDEZFZABGZHZFZBCGZHZFZACGZHZFZUIUJULIZABJZBCJZACJZIZFCBKLABKLMLACKLBCKLMLNLBAKLCAKLMLNLOPOQEVBVCVGVBUIUJULVBUSUIUSVARZUSUPUIUPURRZUPUMUIUMUORZUMUKUIUKULRZUKUIUIUIUJRUISTTTTTVBUSUJVHUSUPUJVIUPUMUJVJUMUKUJVKUIUJUATTTTVBUSULVHUSUPULVIUPUMULVJUKULUATTTUBVBVDVEVFVBVDUOVBUSUOVHUSUPUOVIUMUOUATTVDUOUCVBABUDUEUFVBVEURVBUSURVHUPURUATVEURUCVBBCUDUEUFVBVFVAUSVAUAVFVAUCVBACUDUEUFUBUGABCUHT $.
$}
