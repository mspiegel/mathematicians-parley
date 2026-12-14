$( tests/stdlib/matrices/a-real-transpose-twice, elaborated from tests/stdlib/matrices.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/proved.mm $]

${
  tests.stdlib.matrices.a-real-transpose-twice $p |- ( ( ( A e. NN /\ B e. NN ) /\ C e. ( RR ^m ( ( 1 ... A ) X. ( 1 ... B ) ) ) ) -> tpos tpos C = C ) $=
    ( cn wcel wa cr c1 cfz co cxp cmap simpl id syl simpr cc wss gmrcmapss a1i sseldd gmctpostpos ) ADEZBDEZFZCGHAIJZHBIJZKZLJZEZFZBACUKUEUCUEUJMZUEUCUCUCUDMUCNOOUKUEUDULUCUDPOUKUIQUHLJZCUIUMRUKUHSTUEUJPUAUB $.
$}
