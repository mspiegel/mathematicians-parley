$( tests/elaborator/real-arithmetic-logarithms/an-exponential-of-a-logarithm, elaborated from tests/elaborator/real-arithmetic-logarithms.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.elaborator.real-arithmetic-logarithms.an-exponential-of-a-logarithm $p |- ( exp ` ( log ` 5 ) ) = 5 $=
    ( c5 clog cfv ce wceq wtru c1 cmul co eqidd fveq2d cexp eqid oveq12i 5nn0 numexp1 eqtri eqtr4i a1i crp wcel cz cr 5re cc0 clt wbr 5pos elrpd 1z relogexp syl2anc eqtrd ax-1cn mulridi eqcomd cc relogcld recnd exp1 syl cn0 1nn0 expcld mullid oveq12d wa jca mul4 eqtr4d reeflogd mptru ) ABCZDCZAEFVNAAFVNAAFVNVNAFVMVMDFVMGVMHIZVMFVMVOVOFVMVOVOFVMVMVOFAABFAJZKFVMAGLIZBCZVOFAVQBAVQEZFAAVQAMZVQVQAAAGGLVTGMZNZAOPZQZRZSZKZFATUAZGUBUAZVRVOEZFAAUCUAZFUDSZUEAUFUGZFUHSZUIZWIFUJSZAGUKZULZUMZUMFVOJUMFVOGVMGLIZHIZVOFVOGGHIZXAHIZXAFGXBVMXAHFXBGXBGEZFGUNUOZSZUPZFVMWTXAFWTVMFVMUQUAZWTVMEZFVMFAWOURZUSZVMUTZVAZUPZFXAWTFWTUQUAZXAWTEZFVMGXKGVBUAZFVCSZVDZWTVEZVAZUPZUMZVFZFXCXCXAFGUQUAZYEVGZYEXOVGZVGZXCXCEZFYFYGFYEYEYEFUNSZYJVHZFYEXOYJXSVHZVHZGGGWTVIZVAZFXBGXAWTHXFYAVFZUMZUMZYRVJUMFVMVOWSUPUMKFAWOVKUMVPUMVPVJVL $.
$}
