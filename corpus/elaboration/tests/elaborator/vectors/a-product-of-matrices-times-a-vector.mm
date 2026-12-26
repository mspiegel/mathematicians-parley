$( tests/elaborator/vectors/a-product-of-matrices-times-a-vector, elaborated from tests/elaborator/vectors.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/proved.mm $]

${
  $d A k $.
  $d B k $.
  $d C k $.
  $d D k $.
  $d E k $.
  $d F k $.
  tests.elaborator.vectors.a-product-of-matrices-times-a-vector $p |- ( ( ( ( ( ( A e. NN /\ B e. NN ) /\ C e. NN ) /\ D e. ( RR ^m ( ( 1 ... A ) X. ( 1 ... B ) ) ) ) /\ E e. ( RR ^m ( ( 1 ... B ) X. ( 1 ... C ) ) ) ) /\ F e. ( RR ^m ( ( 1 ... C ) X. ( 1 ... 1 ) ) ) ) -> ( ( D ( CCfld maMul <. ( 1 ... A ) , ( 1 ... B ) , ( 1 ... C ) >. ) E ) ( CCfld maMul <. ( 1 ... A ) , ( 1 ... C ) , ( 1 ... 1 ) >. ) F ) = ( D ( CCfld maMul <. ( 1 ... A ) , ( 1 ... B ) , ( 1 ... 1 ) >. ) ( E ( CCfld maMul <. ( 1 ... B ) , ( 1 ... C ) , ( 1 ... 1 ) >. ) F ) ) ) $=
    ( cn wcel wa cr c1 cfz co cxp cmap ccnfld cotp cmmul vk fzfid simpl simpr syl gmcress gmcamuclr gmcfn cv cfv cexp cmul cc wceq adantr gmvalcn exp1 eqcomd cn0 1nn0 a1i expcld mullid eqtrd eqtr4d eqidd 3eqtr4d eqfnfvd oveq12d gmcamuass oveq2d ) AGHZBGHZIZCGHZIZDJKALMZKBLMZNZOMZHZIZEJVPKCLMZNZOMZHZIZFJWAKKLMZNZOMZHZIZDEFPVPWAWFQZRMZMZPVOVPWFQZRMZMZWPDEPVOVPWAQZRMZMZFPVOWAWFQZRMZMZWPWJSVOWFNZWPWPWJXCWPWJVOVPWFDWMWJKATZWJKBTZWJKKTZWJVQDWJWEVSWEWIUAZWEVTVSVTWDUAZVNVSUBZUCZUCZUDZWJVPWAWFEFXEWJKCTZXFWJWBEWJWEWDXGVTWDUBZUCZUDZWJWGFWEWIUBZUDZUEZUEZUFZYAWJSUGZXCHZIZYBWPUHZYEYEYEYDYEKYEKUIMZUJMZYEYDYEYFYGYDYFYEYDYEUKHZYFYEULZYDXCYBWPWJWPUKXCOMZHZYCXTUMZWJYCUBZUNZYEUOZUCZUPZYDYGYFYDYFUKHZYGYFULZYDYEKYNKUQHZYDURUSZUTZYFVAZUCZUPZVBZUUFVCYDYEVDZUUGVEVFWJXBXBWPWJWSWSFFXAWJWSWSWSWJDDEEWRWJDVDZWJEVDZVGWJWSVDVBWJFVDZVGWJXBWPWPWJXBWPWPWJWFVOVPWADEFXDXEXMXFXLXPXRVHWJWMWMDWOWJWMVDZVIVBWJWPVDZVBVBWJWPWPWPWJDDWMWMWOUUHWJWMWMWMWJEEFFWLUUIUUJVGUUKVBVGUULVBVE $.
$}
