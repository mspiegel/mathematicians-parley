$( tests/elaborator/an-obtain-in-another-order/an-obtain-in-another-order, elaborated from tests/elaborator/an-obtain-in-another-order.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/definitions.mm $]

${
  $d k m $.
  $d A k m $.
  tests.elaborator.an-obtain-in-another-order.an-obtain-in-another-order $p |- ( ( A e. ZZ /\ E. m e. ZZ ( ( A < m /\ 0 < m ) /\ ( m ^ 2 ) = 4 ) ) -> E. m e. ZZ ( ( m ^ 2 ) = 4 /\ A < m ) ) $=
    ( cz wcel cv clt wbr cc0 wa c2 cexp co c4 wceq wrex vk simpr wb id breq2d anbi12d oveq1d eqeq1d cbvrexvw a1i mpbid simpl syl jca rspcev ex rexlimdva mpd ) ACDZABEZFGZHUOFGZIZUOJKLZMNZIZBCOZIZAPEZFGZHVDFGZIZVDJKLZMNZIZPCOZUTUPIZBCOZVCVBVKUNVBQVBVKRVCVAVJBPCUOVDNZURVGUTVIVNUPVEUQVFVNUOVDAFVNSZTZVNUOVDHFVOTUAVNUSVHMVNUOVDJKVOUBZUCZUAUDUEUFVCVJVMPCVCVDCDZIZVJVMVTVJIZVSVIVEIZIVMWAVSWBWAVTVSVTVJUGVCVSQUHWAVIVEWAWBVIWAWBVFIZWBWAWBVFWAVIVEWAVJVIVTVJQZVGVIQZUHZWAVGVEWAVJVGWDVGVIUGZUHZVEVFUGZUHZUIZWAVGVFWHVEVFQZUHZUIZWBVFUGZUHZVIVEUGUHWAWBVEWPVIVEQUHUIUIVLWBBVDCVNUTVIUPVEVRVPUAUJUHUKULUM $.
$}
