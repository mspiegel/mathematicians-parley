$( tests/elaborator/a-negative-power-by-arithmetic/a-negative-power-in-a-system, elaborated from tests/elaborator/a-negative-power-by-arithmetic.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.elaborator.a-negative-power-by-arithmetic.a-negative-power-in-a-system $p |- ( 1 ^ -u 1 ) e. NN $=
    ( c1 cneg cexp co cn wcel wtru 1nn a1i eqidd oveq12d cdiv cc ax-1cn cc0 wne ax-1ne0 cz 1z expnegd cmul wceq mulridi eqcomd oveq1d mulcld exp1 syl eqtrd oveq2d div1 wa jca mul4 mulrid eqtr4d wb mulne0d divmuleq syl2anc mpbird eleq1d mptru ) AABZCDZEFZGVFAEFZVGGHIGVEAEGVEVEAGAAVDVDCGAJGVDJKGVEAAACDZLDZAGAAAMFZGNIZAOPZGQIZARFGSITGVIAAUADZVNLDZAGAVNVHVNLGVNAVNAUBZGANUCZIZUDZGVHVNACDZVNGAVNACVSUEGVNMFZVTVNUBGAAVKVKUFZVNUGUHUIKGAVOVOGAVNVOVSGVOVNGVOVNALDZVNGVNAVNLVRUJGWAWCVNUBWBVNUKUHUIUDUIGVOVOUBZVNVNUADZWEUBZGWEWEGWEVNWEGWEWEVNGVNVNVNVNUAGVNWEVNGAVNAVNUAVSVSKZGWEWEVNGVJVJULZWHULZWFGWHWHGVJVJVKVKUMZWJUMZAAAAUNZUHZGVNAVNAUAVRGVJVPVKAUOZUHZKZUIZUIZWRKZWQUIZWTUPUDGWAWAULWAVNOPZULZXBULWDWFUQGWAWAWBWBUMGXBXBGWAXAWBGAAVKVKVMVMURZUMZXDUMVNVNVNVNUSUTVAUIUPUIUIVBVAVC $.
$}
