$( tests/stdlib/matrices/a-real-determinant, elaborated from tests/stdlib/matrices.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/proved.mm $]

${
  $d m x $.
  $d A m x $.
  $d B m x $.
  tests.stdlib.matrices.a-real-determinant $p |- ( ( A e. NN /\ B e. ( RR ^m ( ( 1 ... A ) X. ( 1 ... A ) ) ) ) -> ( ( ( 1 ... A ) maDet CCfld ) ` B ) = sum_ m e. ( Base ` ( SymGrp ` ( 1 ... A ) ) ) ( ( ( pmSgn ` dom m ) ` m ) x. prod_ x e. ( 1 ... A ) ( x B ( m ` x ) ) ) ) $=
    ( cn wcel cr c1 cfz co cxp cmap wa cc wss gmrcmapss a1i simpr sseldd gmcdetleib ) BEFZCGHBIJZUBKZLJZFZMZACBDUFUDNUCLJZCUDUGOUFUCPQUAUERST $.
$}
