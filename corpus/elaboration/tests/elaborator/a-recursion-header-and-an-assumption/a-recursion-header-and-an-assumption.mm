$( tests/elaborator/a-recursion-header-and-an-assumption/a-recursion-header-and-an-assumption, elaborated from tests/elaborator/a-recursion-header-and-an-assumption.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/definitions.mm $]

${
  $d j m r s $.
  tests.elaborator.a-recursion-header-and-an-assumption.a-recursion-header-and-an-assumption $p |- ( ( ( r e. NN0 |-> ( frecs ( < , NN0 , ( m e. _V , j e. _V |-> if ( m = 0 , 0 , ( ( j ` ( m - 1 ) ) + 1 ) ) ) ) ` r ) ) ` 1 ) = 2 -> ( ( ( r e. NN0 |-> ( frecs ( < , NN0 , ( m e. _V , j e. _V |-> if ( m = 0 , 0 , ( ( j ` ( m - 1 ) ) + 1 ) ) ) ) ` r ) ) ` 1 ) + 1 ) = 3 ) $=
    ( c1 cn0 cv clt cvv cc0 wceq cmin co cfv caddc cif cmpo cfrecs cmpt c2 vs wex c3 wcel nn0ex a1i mptexg syl elisset wa simpl id simpr fveq1d eqeq1d bicomd mpbid oveq1d eqid oveq12i 2p1e3 eqtri eqtr4i eqtrd ex exlimdv mpd ) DCECFZEGBAHHBFZIJZIVHDKLZAFZMZDNLZOZPZQZMZRZMZSJZTFZVRJZTUAZVSDNLZUBJZVTVRHUCZWCVTEHUCZWFWGVTUDUECEVQHUFUGTVRHUHUGVTWBWETVTWBWEVTWBUIZDWAMZDNLZUBJWEWHWJSDNLZUBWHWISDNWHVTWISJZWHVTVTVTWBUJVTUKUGWHWLVTWHWIVSSWHDWAVRVTWBULZUMZUNUOUPUQWKUBJWHWKUBUBWKWKUBSSDDNSURDURUSUTVAUBURVBUEVCWHWJWDUBWHWIVSDNWNUQUNUPVDVEVF $.
$}
