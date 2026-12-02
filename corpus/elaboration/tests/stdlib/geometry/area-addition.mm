$( tests/stdlib/geometry/area-addition, elaborated from tests/stdlib/geometry.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/proved.mm $]

${
  tests.stdlib.geometry.area-addition $p |- ( ( ( ( ( ( A e. CC /\ B e. CC ) /\ C e. CC ) /\ D e. CC ) /\ ( ( ( -. A = B /\ -. B = C ) /\ -. A = C ) /\ -. ( ( C - A ) / ( B - A ) ) e. RR ) ) /\ ( B =/= D /\ ( ( C - D ) / ( B - D ) ) e. RR /\ ( ( C - D ) / ( B - D ) ) < 0 ) ) -> ( ( ( 1 / 2 ) x. ( ( abs ` ( B - C ) ) x. ( abs ` ( A - C ) ) ) ) x. ( abs ` ( sin ` ( ( B - C ) ang ( A - C ) ) ) ) ) = ( ( ( ( 1 / 2 ) x. ( ( abs ` ( B - D ) ) x. ( abs ` ( A - D ) ) ) ) x. ( abs ` ( sin ` ( ( B - D ) ang ( A - D ) ) ) ) ) + ( ( ( 1 / 2 ) x. ( ( abs ` ( D - C ) ) x. ( abs ` ( A - C ) ) ) ) x. ( abs ` ( sin ` ( ( D - C ) ang ( A - C ) ) ) ) ) ) ) $=
    ( cc wcel wa wceq wn cmin co cdiv cr wne cc0 clt wbr w3a c1 c2 cabs cfv cmul cang csin caddc simpl id syl simpr jca simpld wb df-ne a1i bicomd mpbid simprd simp1d mpbird simp2d simp3d 3jca gareaadd ) AEFZBEFZGZCEFZGZDEFZGZABHZIZBCHZIZGZACHZIZGZCAJKZBAJKZLKZMFZIZGZGZBDNZCDJKZBDJKZLKZMFZWJOPQZRZGZWNSTLKZBCJKZUAUBACJKZUAUBZUCKUCKWPWQUDKUEUBUAUBUCKWOWIUAUBADJKZUAUBUCKUCKWIWSUDKUEUBUAUBUCKWODCJKZUAUBWRUCKUCKWTWQUDKUEUBUAUBUCKUFKHWNWFWMWNVKWEWNVIVJWNVGVHWNVEVFWNWFVEWFWMUGZWFVKVEVKWEUGZVKVIVEVIVJUGZVIVGVEVGVHUGZVGVEVEVEVFUGVEUHUIUIUIUIUIWNWFVFXAWFVKVFXBVKVIVFXCVIVGVFXDVEVFUJUIUIUIUIUKWNWFVHXAWFVKVHXBVKVIVHXCVGVHUJUIUIUIUKWNWFVJXAWFVKVJXBVIVJUJUIUIUKWNVSWDWNVPVRWNVMVOWNABNZVMWNVMXEWNVMVOWNVPVRWNVSWDWNWFWEXAVKWEUJZUIZULZULZULWNXEVMXEVMUMZWNABUNZUOZUPUQXLUQWNBCNZVOWNVOXMWNVMVOXIURWNXMVOXMVOUMZWNBCUNZUOZUPUQXPUQUKWNACNZVRWNVRXQWNVPVRXHURWNXQVRXQVRUMZWNACUNZUOZUPUQXTUQUKWNVSWDXGURUKUKWNWGWKWLWNWGBDHZIZWNWGYBWNWGWKWLWFWMUJZUSWGYBUMZWNBDUNZUOZUQYFUTWNWGWKWLYCVAWNWGWKWLYCVBVCUKDABCVDUI $.
$}
