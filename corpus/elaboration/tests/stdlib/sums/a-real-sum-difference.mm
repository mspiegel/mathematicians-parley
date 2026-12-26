$( tests/stdlib/sums/a-real-sum-difference, elaborated from tests/stdlib/sums.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  $d A k $.
  $d B k $.
  $d C k $.
  $d D k $.
  tests.stdlib.sums.a-real-sum-difference $p |- ( ( ( ( A e. ZZ /\ B e. ZZ ) /\ C : ( A ... B ) --> RR ) /\ D : ( A ... B ) --> RR ) -> sum_ k e. ( A ... B ) ( ( C ` k ) - ( D ` k ) ) = ( sum_ k e. ( A ... B ) ( C ` k ) - sum_ k e. ( A ... B ) ( D ` k ) ) ) $=
    ( cz wcel wa cfz co cr wf cv cfv cfn fzfi a1i cc simpl simpr syl ffvelcdmda recn fsumsub ) AFGZBFGZHZABIJZKCLZHZUHKDLZHZUHEMZCNZUMDNZEUHOGULABPQULUMUHGZHZUNKGUNRGULUHKUMCULUJUIUJUKSUGUITUAUBUNUCUAUQUOKGUORGULUHKUMDUJUKTUBUOUCUAUD $.
$}
