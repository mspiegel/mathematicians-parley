$( tests/stdlib/sums/a-real-product-extended, elaborated from tests/stdlib/sums.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/proved.mm $]

${
  $d A k $.
  $d B k $.
  $d C k $.
  tests.stdlib.sums.a-real-product-extended $p |- ( ( ( ( A e. ZZ /\ B e. ZZ ) /\ A <_ ( B + 1 ) ) /\ C : ( A ... ( B + 1 ) ) --> RR ) -> prod_ k e. ( A ... ( B + 1 ) ) ( C ` k ) = ( prod_ k e. ( A ... B ) ( C ` k ) x. ( C ` ( B + 1 ) ) ) ) $=
    ( cz wcel wa c1 caddc co cle wbr cfz cr wf cv cfv simpl id syl simpr cc ffvelcdmda recn wceq fveq2d gfprodp1 ) AEFZBEFZGZABHIJZKLZGZAUKMJZNCOZGZDPZCQZUKCQDABUPUMUHUMUORZUMUJUHUJULRZUJUHUHUHUIRUHSTTTUPUMUIUSUMUJUIUTUHUIUATTUPUMULUSUJULUATUPUQUNFGURNFURUBFUPUNNUQCUMUOUAUCURUDTUQUKUEZUQUKCVASUFUG $.
$}
