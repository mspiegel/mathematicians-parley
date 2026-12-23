$( tests/stdlib/sums/a-real-product-empty-range, elaborated from tests/stdlib/sums.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/proved.mm $]

${
  $d A k $.
  $d B k $.
  $d C k $.
  tests.stdlib.sums.a-real-product-empty-range $p |- ( ( ( ( A e. ZZ /\ B e. ZZ ) /\ B < A ) /\ C : ( A ... B ) --> RR ) -> prod_ k e. ( A ... B ) ( C ` k ) = 1 ) $=
    ( cz wcel wa clt wbr cfz co cr wf cv cfv simpl id syl simpr gfprod0 ) AEFZBEFZGZBAHIZGZABJKZLCMZGZDNCODABUHUEUAUEUGPZUEUCUAUCUDPZUCUAUAUAUBPUAQRRRUHUEUBUIUEUCUBUJUAUBSRRUHUEUDUIUCUDSRT $.
$}
