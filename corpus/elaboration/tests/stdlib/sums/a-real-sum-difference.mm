$( tests/stdlib/sums/a-real-sum-difference, elaborated from tests/stdlib/sums.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/definitions.mm $]

${
  $d A k $.
  $d B k $.
  $d C k $.
  $d D k $.
  tests.stdlib.sums.a-real-sum-difference $p |- ( ( ( ( A e. ZZ /\ B e. ZZ ) /\ C : ( A ... B ) --> RR ) /\ D : ( A ... B ) --> RR ) -> sum_ k e. ( A ... B ) ( ( C ` k ) - ( D ` k ) ) = ( sum_ k e. ( A ... B ) ( C ` k ) - sum_ k e. ( A ... B ) ( D ` k ) ) ) $=
    ( cz wcel wa cfz co cr wf cv cfv cfn fzfi a1i cc simpl simpr syl ffvelcdmda recn fsumsub ) AFGZBFGZHZABIJZKCLZHZUHKDLZHZUHEMZCNZUMDNZEUHOGULABPQULUMUHGZHZUNKGUNRGULUHKUMCULUJUIUJUKSUGUITUAUBUNUCUAUQUOKGUORGULUHKUMDUJUKTUBUOUCUAUD $.
$}
