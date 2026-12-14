$( tests/stdlib/matrices/a-real-determinant, elaborated from tests/stdlib/matrices.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/proved.mm $]

${
  $d m x $.
  $d A m x $.
  $d B m x $.
  tests.stdlib.matrices.a-real-determinant $p |- ( ( A e. NN0 /\ B e. ( RR ^m ( ( 1 ... A ) X. ( 1 ... A ) ) ) ) -> ( ( ( 1 ... A ) maDet CCfld ) ` B ) = sum_ m e. ( Base ` ( SymGrp ` ( 1 ... A ) ) ) ( ( ( pmSgn ` dom m ) ` m ) x. prod_ x e. ( 1 ... A ) ( x B ( m ` x ) ) ) ) $=
    ( cn0 wcel cr c1 cfz co cxp cmap wa cc wss gmrcmapss a1i simpr sseldd gmcdetleib ) BEFZCGHBIJZUBKZLJZFZMZACBDUFUDNUCLJZCUDUGOUFUCPQUAUERST $.
$}
