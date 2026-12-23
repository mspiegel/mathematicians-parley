$( tests/stdlib/geometry/angle-addition-inside, elaborated from tests/stdlib/geometry.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/proved.mm $]

${
  tests.stdlib.geometry.angle-addition-inside $p |- ( ( ( ( ( ( ( A e. CC /\ B e. CC ) /\ C e. CC ) /\ D e. CC ) /\ ( ( ( -. A = B /\ -. B = C ) /\ -. A = C ) /\ -. ( ( C - A ) / ( B - A ) ) e. RR ) ) /\ 0 < ( ( Im ` ( ( D - A ) / ( B - A ) ) ) x. ( Im ` ( ( C - A ) / ( B - A ) ) ) ) ) /\ 0 < ( ( Im ` ( ( D - A ) / ( C - A ) ) ) x. ( Im ` ( ( B - A ) / ( C - A ) ) ) ) ) -> ( ( abs ` ( ( B - A ) ang ( D - A ) ) ) + ( abs ` ( ( D - A ) ang ( C - A ) ) ) ) = ( abs ` ( ( B - A ) ang ( C - A ) ) ) ) $=
    ( cc wcel wa wceq wn cmin co cdiv cr cc0 cim cfv cmul clt wbr cang cabs caddc simpl id syl simpr jca wne simpld wb df-ne a1i bicomd mpbid simprd gangaddin ) AEFZBEFZGZCEFZGZDEFZGZABHZIZBCHZIZGZACHZIZGZCAJKZBAJKZLKZMFZIZGZGZNDAJKZVMLKZOPZVNOPZQKZRSZGZNVSVLLKZOPZVMVLLKZOPZQKZRSZGZWLVMVSTKUAPVSVLTKUAPUBKVMVLTKUAPHWLWEWKWLVRWDWLVCVQWLVAVBWLUSUTWLUQURWLWEUQWEWKUCZWEVRUQVRWDUCZVRVCUQVCVQUCZVCVAUQVAVBUCZVAUSUQUSUTUCZUSUQUQUQURUCUQUDUEUEUEUEUEUEWLWEURWMWEVRURWNVRVCURWOVCVAURWPVAUSURWQUQURUFUEUEUEUEUEUGWLWEUTWMWEVRUTWNVRVCUTWOVCVAUTWPUSUTUFUEUEUEUEUGWLWEVBWMWEVRVBWNVRVCVBWOVAVBUFUEUEUEUGWLVKVPWLVHVJWLVEVGWLABUHZVEWLVEWRWLVEVGWLVHVJWLVKVPWLWEVQWMWEVRVQWNVCVQUFZUEZUEZUIZUIZUIWLWRVEWRVEUJZWLABUKZULZUMUNXFUNWLBCUHZVGWLVGXGWLVEVGXCUOWLXGVGXGVGUJZWLBCUKZULZUMUNXJUNUGWLACUHZVJWLVJXKWLVHVJXBUOWLXKVJXKVJUJZWLACUKZULZUMUNXNUNUGWLVKVPXAUOUGUGWLWEWDWMVRWDUFUEUGWEWKUFUGABCDUPUE $.
$}
