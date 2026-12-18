$( tests/stdlib/divisibility/odd-minus-even, elaborated from tests/stdlib/divisibility.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/proved.mm $]

${
  $d A k $.
  $d B k $.
  tests.stdlib.divisibility.odd-minus-even $p |- ( ( ( ( A e. ZZ /\ ( A e. ZZ /\ -. 2 || A ) ) /\ B e. ZZ ) /\ E. k e. ZZ B = ( 2 x. k ) ) -> ( ( A - B ) e. ZZ /\ -. 2 || ( A - B ) ) ) $=
    ( cz wcel c2 cdvds wbr wn wa cv cmul co wceq wrex cmin simpl simpr syl simprd jca gomeo ) ADEZUCFAGHZIZJZJZBDEZJZBFCKZLMZNZCDOZJZUFUHUMJZJABPMZDEFUPGHIJUNUFUOUNUCUEUNUFUCUNUIUFUIUMQZUIUGUFUGUHQZUCUFRZSZSZUCUEQSUNUCUEVATUAUNUHUMUNUIUHUQUGUHRSUIUMRUAUAABCUBS $.
$}
