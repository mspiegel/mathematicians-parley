$( tests/elaborator/a-function-put-inside-its-domain/a-function-put-under-a-binder, elaborated from tests/elaborator/a-function-put-inside-its-domain.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  $d j k m t x $.
  $d A j k m t x $.
  tests.elaborator.a-function-put-inside-its-domain.a-function-put-under-a-binder $p |- ( ( ( A : ( RR \ { 0 } ) --> RR /\ A = ( t e. ( RR \ { 0 } ) |-> ( t + 1 ) ) ) /\ A. x e. ( RR \ { 0 } ) ( A ` x ) < 5 ) -> A. x e. ( RR \ { 0 } ) ( x + 1 ) < 5 ) $=
    ( cr cc0 csn cdif wf cv c1 caddc co cmpt wceq wa cfv c5 clt wbr wral simpr vm wb vk id fveq2d breq1d cbvralvw bitr4i a1i wcel simpl syl fveq1d ralbidva bitrd vj cvv eqid oveq1d ovex fvmptd3 mpbid ) DEFZGZDCHZCBVEBIZJKLZMZNZOZAIZCPZQRSZAVETZOZVOVLJKLZQRSZAVETZVKVOUAVPVOVLVIPZQRSZAVETZVSVPVOUBIZVIPZQRSZUBVETZWBVPVOWCCPZQRSZUBVETZWFVOWIUCVPVOUDIZCPZQRSZUDVETWIVNWLAUDVEVLWJNZVMWKQRWMVLWJCWMUEZUFUGUHWHWLUBUDVEWCWJNZWGWKQRWOWCWJCWOUEZUFUGUHUIUJVPWHWEUBVEVPWCVEUKZOZWGWDQRWRWCCVIWRVPVJVPWQULVPVKVJVKVOULVFVJUAUMUMUNUGUOUPWFWBUCVPWFUQIZVIPZQRSZUQVETZWBWEXAUBUQVEWCWSNZWDWTQRXCWCWSVIXCUEZUFZUGZUHZWAXAAUQVEVLWSNZVTWTQRXHVLWSVIXHUEZUFZUGZUHZUIUJUPVPWBWCJKLZQRSZUBVETZVSVPWBWFXOWBWFUCVPWBXBWFXLXGUIUJVPWEXNUBVEWRWDXMQRWRBWCVHXMVEVIURVIUSVGWCNZVGWCJKXPUEUTVPWQUAXMURUKWRWCJKVAUJVBUGUOUPXOVSUCVPXOWJJKLZQRSZUDVETVSXNXRUBUDVEWOXMXQQRWOWCWJJKWPUTUGUHVRXRAUDVEWMVQXQQRWMVLWJJKWNUTUGUHUIUJUPUPVC $.
$}
