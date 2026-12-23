$( tests/elaborator/a-premise-that-is-the-scope/an-odd-number-found-by-cases, elaborated from tests/elaborator/a-premise-that-is-the-scope.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/proved.mm $]

${
  $d A k $.
  tests.elaborator.a-premise-that-is-the-scope.an-odd-number-found-by-cases $p |- ( ( A e. ZZ /\ -. 2 || A ) -> E. k e. ZZ A = ( ( 2 x. k ) + 1 ) ) $=
    ( cz wcel c2 cdvds wbr wn wa cv cmul co c1 caddc wceq wrex id wb simpl syl goddform mpbid ) ACDZEAFGZHZIZUFAEBJZKLZMNLZOZBCPZUFQUFUCUFUKRUFUCUCUCUESUCQTBAUATUB $.
$}
