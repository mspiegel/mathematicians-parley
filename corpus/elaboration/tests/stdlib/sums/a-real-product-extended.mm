$( tests/stdlib/sums/a-real-product-extended, elaborated from tests/stdlib/sums.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/proved.mm $]

${
  $d A k $.
  $d B k $.
  $d C k $.
  tests.stdlib.sums.a-real-product-extended $p |- ( ( ( ( A e. ZZ /\ B e. ZZ ) /\ A <_ ( B + 1 ) ) /\ C : ( A ... ( B + 1 ) ) --> RR ) -> prod_ k e. ( A ... ( B + 1 ) ) ( C ` k ) = ( prod_ k e. ( A ... B ) ( C ` k ) x. ( C ` ( B + 1 ) ) ) ) $=
    ( cz wcel wa c1 caddc co cle wbr cfz cr wf cv cfv simpl id syl simpr cc ffvelcdmda recn wceq fveq2d gfprodp1 ) AEFZBEFZGZABHIJZKLZGZAUKMJZNCOZGZDPZCQZUKCQDABUPUMUHUMUORZUMUJUHUJULRZUJUHUHUHUIRUHSTTTUPUMUIUSUMUJUIUTUHUIUATTUPUMULUSUJULUATUPUQUNFGURNFURUBFUPUNNUQCUMUOUAUCURUDTUQUKUEZUQUKCVASUFUG $.
$}
