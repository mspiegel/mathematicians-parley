$( tests/elaborator/an-obtain-in-another-order/an-obtain-in-another-order, elaborated from tests/elaborator/an-obtain-in-another-order.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  $d k m $.
  $d A k m $.
  tests.elaborator.an-obtain-in-another-order.an-obtain-in-another-order $p |- ( ( A e. ZZ /\ E. m e. ZZ ( ( A < m /\ 0 < m ) /\ ( m ^ 2 ) = 4 ) ) -> E. m e. ZZ ( ( m ^ 2 ) = 4 /\ A < m ) ) $=
    ( cz wcel cv clt wbr cc0 wa c2 cexp co c4 wceq wrex vk simpr wb id breq2d anbi12d oveq1d eqeq1d cbvrexvw a1i mpbid simpl syl jca rspcev ex rexlimdva mpd ) ACDZABEZFGZHUOFGZIZUOJKLZMNZIZBCOZIZAPEZFGZHVDFGZIZVDJKLZMNZIZPCOZUTUPIZBCOZVCVBVKUNVBQVBVKRVCVAVJBPCUOVDNZURVGUTVIVNUPVEUQVFVNUOVDAFVNSZTZVNUOVDHFVOTUAVNUSVHMVNUOVDJKVOUBZUCZUAUDUEUFVCVJVMPCVCVDCDZIZVJVMVTVJIZVSVIVEIZIVMWAVSWBWAVTVSVTVJUGVCVSQUHWAVIVEWAWBVIWAWBVFIZWBWAWBVFWAVIVEWAVJVIVTVJQZVGVIQZUHZWAVGVEWAVJVGWDVGVIUGZUHZVEVFUGZUHZUIZWAVGVFWHVEVFQZUHZUIZWBVFUGZUHZVIVEUGUHWAWBVEWPVIVEQUHUIUIVLWBBVDCVNUTVIUPVEVRVPUAUJUHUKULUM $.
$}
