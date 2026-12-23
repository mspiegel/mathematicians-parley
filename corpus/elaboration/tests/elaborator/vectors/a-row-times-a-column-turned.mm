$( tests/elaborator/vectors/a-row-times-a-column-turned, elaborated from tests/elaborator/vectors.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/proved.mm $]

${
  tests.elaborator.vectors.a-row-times-a-column-turned $p |- ( ( ( A e. NN /\ B e. ( RR ^m ( ( 1 ... A ) X. ( 1 ... 1 ) ) ) ) /\ C e. ( RR ^m ( ( 1 ... A ) X. ( 1 ... 1 ) ) ) ) -> ( 1 ( tpos B ( CCfld maMul <. ( 1 ... 1 ) , ( 1 ... A ) , ( 1 ... 1 ) >. ) C ) 1 ) = ( 1 ( tpos C ( CCfld maMul <. ( 1 ... 1 ) , ( 1 ... A ) , ( 1 ... 1 ) >. ) B ) 1 ) ) $=
    ( cn wcel cr c1 cfz co cxp cmap wa ctpos ccnfld cotp cmmul cexp cmul cc wceq cop cfv df-ov a1i fzfid simpl simpr syl gmcress tposmap gmcamuclr 1nn elfz1end mpbi opelxpd gmvalcn eqeltrd exp1 eqcomd cn0 1nn0 expcld mullid eqtrd eqtr4d eqidd oveq12d oveqd ovtpos gmctposmul gmctposinv eqtr3d 3eqtrd 3eqtr4d ) ADEZBFGAHIZGGHIZJZKIZEZLZCVSEZLZGGBMZCNVQVPVQOZPIZIZIZWHWHGGCMZBWFIZIZWCWHGWHGQIZRIZWHWCWHWLWMWCWLWHWCWHSEZWLWHTZWCWHGGUAZWGUBZSWHWQTZWCGGWGUCZUDZWCVQVQJZWPWGWCVQVPVQWDCWCGGUEZWCGAUEZXBWCBSVRKIZEZWDSVQVPJZKIZEZWCVRBWCWAVTWAWBUFZVOVTUGZUHZUIZBSVPVQUJZUHZWCVRCWAWBUGZUIZUKZWCGGVQVQGVQEZWCGDEZXRULGUMZUNZUDZYBUOZUPZUQZWHURZUHZUSZWCWMWLWCWLSEZWMWLTZWCWHGYEGUTEZWCVAUDZVBZWLVCZUHZUSZVDZYQVEWCWHVFWCWKWKWPWJUBZWHWCWJWJGGWCWJWJWJWCWIWIBBWFWCWIVFWCBVFVGWCWJVFVDVHWKYRTZWCGGWJUCZUDZWCYRWKWHWCWKYRUUAUSWCGGWJMZIZWKWHUUCWKTWCGGWJVIUDWCUUBWGGGWCUUBWGWGWCUUBWDWIMZWFIWGWCVQVQVPWIBXBXCXBWCCXDEWIXGEXPCSVPVQUJUHXLVJWCWDWDUUDCWFWCWDVFWCVPVQCXPVKVGVDWCWGVFVDVHVLVDVMVN $.
$}
