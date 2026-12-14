$( tests/stdlib/matrices/a-real-determinant-of-a-transpose, elaborated from tests/stdlib/matrices.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/proved.mm $]

${
  tests.stdlib.matrices.a-real-determinant-of-a-transpose $p |- ( ( A e. NN /\ B e. ( RR ^m ( ( 1 ... A ) X. ( 1 ... A ) ) ) ) -> ( ( ( 1 ... A ) maDet CCfld ) ` tpos B ) = ( ( ( 1 ... A ) maDet CCfld ) ` B ) ) $=
    ( cn wcel cr c1 cfz co cxp cmap wa cfn fzfi a1i cc wss gmrcmapss simpr sseldd gmcdettpos ) ACDZBEFAGHZUBIZJHZDZKZUBBUBLDUFFAMNUFUDOUCJHZBUDUGPUFUCQNUAUERST $.
$}
