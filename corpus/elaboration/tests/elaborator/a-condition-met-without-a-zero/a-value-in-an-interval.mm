$( tests/elaborator/a-condition-met-without-a-zero/a-value-in-an-interval, elaborated from tests/elaborator/a-condition-met-without-a-zero.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  $d A x $.
  $d B x $.
  $d C x $.
  tests.elaborator.a-condition-met-without-a-zero.a-value-in-an-interval $p |- ( ( ( ( ( A e. RR /\ B e. RR ) /\ C : RR --> RR ) /\ A. x e. ( 0 [,] A ) ( C ` x ) < 1 ) /\ ( B + 0 ) e. ( 0 [,] A ) ) -> ( C ` B ) < 1 ) $=
    ( cr wcel wa wf cv cfv c1 clt wbr cc0 cicc co wral caddc simpl simpr syl wi cc wceq recn addrid eleq1d mpbid id fveq2d breq1d rspcv mpd ) BEFZCEFZGZEEDHZGZAIZDJZKLMZANBOPZQZGZCNRPZVBFZGZVCCDJZKLMZVGVDVCVDVFSZURVCTUAVGCVBFZVCVIUBVGVFVKVDVFTVGVECVBVGCUCFZVECUDVGUOVLVGVDUOVJVDURUOURVCSURUPUOUPUQSUNUOTUAUAUACUEUACUFUAUGUHVAVIACVBUSCUDZUTVHKLVMUSCDVMUIUJUKULUAUM $.
$}
