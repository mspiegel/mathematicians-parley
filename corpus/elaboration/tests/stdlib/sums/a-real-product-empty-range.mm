$( tests/stdlib/sums/a-real-product-empty-range, elaborated from tests/stdlib/sums.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/proved.mm $]

${
  $d A k $.
  $d B k $.
  $d C k $.
  tests.stdlib.sums.a-real-product-empty-range $p |- ( ( ( ( A e. ZZ /\ B e. ZZ ) /\ B < A ) /\ C : ( A ... B ) --> RR ) -> prod_ k e. ( A ... B ) ( C ` k ) = 1 ) $=
    ( cz wcel wa clt wbr cfz co cr wf cv cfv simpl id syl simpr gfprod0 ) AEFZBEFZGZBAHIZGZABJKZLCMZGZDNCODABUHUEUAUEUGPZUEUCUAUCUDPZUCUAUAUAUBPUAQRRRUHUEUBUIUEUCUBUJUAUBSRRUHUEUDUIUCUDSRT $.
$}
