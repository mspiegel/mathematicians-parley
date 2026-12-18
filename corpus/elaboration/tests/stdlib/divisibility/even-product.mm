$( tests/stdlib/divisibility/even-product, elaborated from tests/stdlib/divisibility.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/proved.mm $]

${
  $d A k $.
  $d B k $.
  tests.stdlib.divisibility.even-product $p |- ( ( ( A e. ZZ /\ E. k e. ZZ A = ( 2 x. k ) ) /\ B e. ZZ ) -> E. k e. ZZ ( A x. B ) = ( 2 x. k ) ) $=
    ( cz wcel c2 cv cmul co wceq wrex wa simpl simpr syl w3a wi 2z a1i id 3jca gevenmul mpd ) ADEZAFCGZHIZJZCDKZLZBDEZLZUHABHIZUFJZCDKZUKUIUHUIUJMZUDUHNOUKFDEZUDUJPUHUNQUKUPUDUJUPUKRSUKUIUDUOUIUDUDUDUHMUDTOOUIUJNUACABUBOUC $.
$}
