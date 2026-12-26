$( tests/elaborator/a-recursion-header-and-an-assumption/a-recursion-header-and-an-assumption, elaborated from tests/elaborator/a-recursion-header-and-an-assumption.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  $d j m r s $.
  tests.elaborator.a-recursion-header-and-an-assumption.a-recursion-header-and-an-assumption $p |- ( ( ( r e. NN0 |-> ( frecs ( < , NN0 , ( m e. _V , j e. _V |-> if ( m = 0 , 0 , ( ( j ` ( m - 1 ) ) + 1 ) ) ) ) ` r ) ) ` 1 ) = 2 -> ( ( ( r e. NN0 |-> ( frecs ( < , NN0 , ( m e. _V , j e. _V |-> if ( m = 0 , 0 , ( ( j ` ( m - 1 ) ) + 1 ) ) ) ) ` r ) ) ` 1 ) + 1 ) = 3 ) $=
    ( c1 cn0 cv clt cvv cc0 wceq cmin co cfv caddc cif cmpo cfrecs cmpt c2 vs wex c3 wcel nn0ex a1i mptexg syl elisset wa simpl id simpr fveq1d eqeq1d bicomd mpbid oveq1d eqid oveq12i 2p1e3 eqtri eqtr4i eqtrd ex exlimdv mpd ) DCECFZEGBAHHBFZIJZIVHDKLZAFZMZDNLZOZPZQZMZRZMZSJZTFZVRJZTUAZVSDNLZUBJZVTVRHUCZWCVTEHUCZWFWGVTUDUECEVQHUFUGTVRHUHUGVTWBWETVTWBWEVTWBUIZDWAMZDNLZUBJWEWHWJSDNLZUBWHWISDNWHVTWISJZWHVTVTVTWBUJVTUKUGWHWLVTWHWIVSSWHDWAVRVTWBULZUMZUNUOUPUQWKUBJWHWKUBUBWKWKUBSSDDNSURDURUSUTVAUBURVBUEVCWHWJWDUBWHWIVSDNWNUQUNUPVDVEVF $.
$}
