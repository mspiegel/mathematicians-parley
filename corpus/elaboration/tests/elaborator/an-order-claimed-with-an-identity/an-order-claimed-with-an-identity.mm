$( tests/elaborator/an-order-claimed-with-an-identity/an-order-claimed-with-an-identity, elaborated from tests/elaborator/an-order-claimed-with-an-identity.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/definitions.mm $]

${
  tests.elaborator.an-order-claimed-with-an-identity.an-order-claimed-with-an-identity $p |- ( ( ( A e. RR /\ B e. RR ) /\ A = B ) -> A <_ ( ( B / 1 ) ^ 1 ) ) $=
    ( cr wcel wa wceq cle wbr c1 cdiv co cexp simpl id syl simpr eqled cc recn div1 oveq1d exp1 eqtrd eqcomd breq2d mpbid ) ACDZBCDZEZABFZEZABGHABIJKZILKZGHUKABUKUIUGUIUJMZUIUGUGUGUHMUGNOOUIUJPQUKBUMAGUKUMBUKUMBILKZBUKULBILUKBRDZULBFUKUHUPUKUIUHUNUGUHPZOZBSZOZBTOUAUKUPUOBFUTBUBOUCUDUEUF $.
$}
