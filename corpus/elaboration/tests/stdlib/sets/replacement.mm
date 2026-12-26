$( tests/stdlib/sets/replacement, elaborated from tests/stdlib/sets.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/proved.mm $]

${
  $d m s x $.
  $d A m s x $.
  $d B m s x $.
  $d C m s x $.
  tests.stdlib.sets.replacement $p |- ( ( ( ( A e. _V /\ A e. _V ) /\ B e. _V ) /\ C : A --> B ) -> ran ( x e. A |-> ( C ` x ) ) e. _V ) $=
    ( cvv wcel wa wf vs cv cfv cmpt crn simpl simpr syl grnmptex wb vm wceq id fveq2d cbvmptv rneqi eleq1i bitr4i a1i mpbid ) BEFZUIGZCEFZGZBCDHZGZIBIJZDKZLZMZEFZABAJZDKZLZMZEFZUNUIUSUNULUIULUMNULUJUIUJUKNUIUIOPPIBUPEQPUSVDRUNUSSBSJZDKZLZMZEFVDURVHEUQVGISBUPVFUOVETZUOVEDVIUAUBUCUDUEVCVHEVBVGASBVAVFUTVETZUTVEDVJUAUBUCUDUEUFUGUH $.
$}
