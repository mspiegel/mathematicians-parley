$( tests/stdlib/divisibility/odd-not-even, elaborated from tests/stdlib/divisibility.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/proved.mm $]

${
  $d A k $.
  tests.stdlib.divisibility.odd-not-even $p |- ( ( A e. ZZ /\ ( A e. ZZ /\ -. 2 || A ) ) -> -. E. k e. ZZ A = ( 2 x. k ) ) $=
    ( cz wcel c2 cdvds wbr wn wa cv cmul co wceq wrex simpr simpl syl simprd jca gnoteven ) ACDZUAEAFGZHZIZIZUDAEBJKLMBCNHUEUAUCUEUDUAUAUDOZUAUCPQUEUAUCUFRSBATQ $.
$}
