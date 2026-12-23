$( tests/elaborator/a-quotient-under-an-inner-binder/a-quotient-under-an-inner-for-all, elaborated from tests/elaborator/a-quotient-under-an-inner-binder.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  $d m x $.
  $d A m x $.
  $d B m x $.
  $d C m x $.
  $d D m x $.
  tests.elaborator.a-quotient-under-an-inner-binder.a-quotient-under-an-inner-for-all $p |- ( ( ( ( ( ( A e. ~P RR /\ B : A --> RR ) /\ C : A --> RR ) /\ A. x e. A -. ( C ` x ) = 0 ) /\ D e. A ) /\ A. x e. A ( ( abs ` ( x - D ) ) < 1 -> ( abs ` ( ( ( B ` x ) / ( C ` x ) ) - ( ( B ` D ) / ( C ` D ) ) ) ) < 1 ) ) -> E. m e. RR ( 0 < m /\ A. x e. A ( ( abs ` ( x - D ) ) < m -> ( abs ` ( ( ( B ` x ) / ( C ` x ) ) - ( ( B ` D ) / ( C ` D ) ) ) ) < 1 ) ) ) $=
    ( cr cpw wcel wf wa cv cfv cc0 wceq wn wral cmin co cabs c1 clt wbr cdiv wi wrex 1re a1i 0lt1 eqidd oveq12d cmul caddc cneg cc ax-1cn mulridi eqcomd mulcld eqeltrd 0cn negsub syl2anc mulm1 syl oveq2d eqtrd negcld mulrid oveq1d mul01 addrid eqtr4d breqtrrd 0re posdifd mpbird simpr jca id breq2d simpl imbi1d ralbidva anbi12d rspcev ) BGHZIZBGCJZKZBGDJZKZALZDMZNOZPZABQZKZEBIZKZWMERSZTMZUAUBUCZWMCMZWNUDSZECMZEDMZUDSZRSZTMZUAUBUCZUEZABQZKZUAGIZNUAUBUCZXMKZKNFLZUBUCZXBXRUBUCZXKUEZABQZKZFGUFXNXOXQXOXNUGUHZXNXPXMXNXPNUANRSZUBUCXNNUAYEUBXPXNUIUHXNYEYEUAXNUAUANNRXNUAUJZXNNUJZUKXNYEUAUAULSZUAXNYEYHNUMSZYHXNYEUANUNZUMSZYIXNYKYEXNUAUOIZNUOIZYKYEOXNUAYHUOXNYHUAYHUAOZXNUAUPUQZUHZURZXNUAUAYLXNUPUHZYRUSZUTXNNNUOYGYMXNVAUHZUTZUANVBVCURXNUAYHYJNUMYQXNYJUAUNZUAULSZNULSZNXNYJUUBNULSZUUDXNYJUUEUUEXNUUEYJXNYMUUEYJOUUANVDVEURXNNNUUBULYGVFVGXNUUBUUCNULXNUUCUUBXNUUBUOIUUCUUBOXNUAYRVHZUUBVIVEURVJVGXNUUCUOIUUDNOXNUUBUAUUFYRUSUUCVKVEVGUKVGXNYHUOIYIYHOYSYHVLVEVGYQVMVGVNXNNUAXNNNGYGNGIXNVOUHUTXNUAUAGYFYDUTVPVQWTXMVRVSVSYCXQFUAGXRUAOZXSXPYBXMUUGXRUANUBUUGVTZWAUUGYAXLABUUGWMBIZKZXTXCXKUUJXRUAXBUBUUJUUGUUGUUGUUIWBUUHVEWAWCWDWEWFVE $.
$}
