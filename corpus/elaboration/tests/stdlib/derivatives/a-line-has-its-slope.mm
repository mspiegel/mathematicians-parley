$( tests/stdlib/derivatives/a-line-has-its-slope, elaborated from tests/stdlib/derivatives.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/derivatives/derivative-linear.mm $]

${
  $d j k m x $.
  $d A j k m x $.
  $d B j k m x $.
  $d C j k m x $.
  tests.stdlib.derivatives.a-line-has-its-slope $p |- ( ( ( ( ( A e. ~P RR /\ B : A --> RR ) /\ C e. RR ) /\ ( ( C - 1 ) (,) ( C + 1 ) ) C_ A ) /\ A. j e. A ( B ` j ) = ( ( 3 x. j ) + 1 ) ) -> A. k e. RR ( 0 < k -> E. m e. RR ( ( 0 < m /\ ( ( C - m ) (,) ( C + m ) ) C_ dom B ) /\ A. x e. RR ( ( 0 < ( abs ` ( x - C ) ) /\ ( abs ` ( x - C ) ) < m ) -> ( abs ` ( ( ( ( B ` x ) - ( B ` C ) ) / ( x - C ) ) - 3 ) ) < k ) ) ) ) $=
    ( cr cpw wcel wf wa c1 cmin co caddc cioo wss cv cfv c3 cmul wceq wral cc0 clt wbr cdm cabs cdiv wi wrex simpl id syl simpr jca 3re a1i 1re 0lt1 eqidd oveq12d cneg cc ax-1cn mulridi eqcomd mulcld eqeltrd 0cn negsub syl2anc mulm1 oveq2d eqtrd negcld mulrid oveq1d mul01 addrid eqtr4d breqtrrd 0re posdifd mpbird stdlib.derivatives.derivative-linear ) BHIZJZBHCKZLZDHJZLZDMNOZDMPOZQOZBRZLZESZCTZUAWSUBOZMPOZUCZEBUDZLZWKUAHJZLZMHJZLZWLLZXHLZUEMUFUGZLZWQLZXDLUEFSZUFUGUEGSZUFUGDXPNODXPPOQOCUHRLUEASZDNOZUITZUFUGXSXPUFUGLXQCTDCTNOXRUJOUANOUITXOUFUGUKAHUDLGHULUKFHUDXEXNXDXEXMWQXEXKXLXEXJXHXEXIWLXEXGXHXEWKXFXEWIWJXEWRWIWRXDUMZWRWMWIWMWQUMZWMWKWIWKWLUMZWKWIWIWIWJUMWIUNUOUOUOUOXEWRWJXTWRWMWJYAWMWKWJYBWIWJUPUOUOUOUQXFXEURUSUQXHXEUTUSZUQXEWRWLXTWRWMWLYAWKWLUPUOUOUQYCUQXEXLUEMUENOZUFUGXEUEMYDUFXLXEVAUSXEYDYDMXEMMUEUENXEMVBZXEUEVBZVCXEYDMMUBOZMXEYDYGUEPOZYGXEYDMUEVDZPOZYHXEYJYDXEMVEJZUEVEJZYJYDUCXEMYGVEXEYGMYGMUCZXEMVFVGZUSZVHZXEMMYKXEVFUSZYQVIZVJXEUEUEVEYFYLXEVKUSZVJZMUEVLVMVHXEMYGYIUEPYPXEYIMVDZMUBOZUEUBOZUEXEYIUUAUEUBOZUUCXEYIUUDUUDXEUUDYIXEYLUUDYIUCYTUEVNUOVHXEUEUEUUAUBYFVOVPXEUUAUUBUEUBXEUUBUUAXEUUAVEJUUBUUAUCXEMYQVQZUUAVRUOVHVSVPXEUUBVEJUUCUEUCXEUUAMUUEYQVIUUBVTUOVPVCVPXEYGVEJYHYGUCYRYGWAUOVPYPWBVPWCXEUEMXEUEUEHYFUEHJXEWDUSVJXEMMHYEYCVJWEWFUQXEWRWQXTWMWQUPUOUQWRXDUPUQABCUAMEFGDMWGUO $.
$}
