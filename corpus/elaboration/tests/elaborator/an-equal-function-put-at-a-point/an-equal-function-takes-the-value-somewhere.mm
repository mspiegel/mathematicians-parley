$( tests/elaborator/an-equal-function-put-at-a-point/an-equal-function-takes-the-value-somewhere, elaborated from tests/elaborator/an-equal-function-put-at-a-point.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  $d k m x $.
  $d A k m x $.
  $d B k m x $.
  $d C k m x $.
  tests.elaborator.an-equal-function-put-at-a-point.an-equal-function-takes-the-value-somewhere $p |- ( ( ( ( ( A e. ~P RR /\ B : A --> RR ) /\ C : A --> RR ) /\ C = B ) /\ E. x e. A ( B ` x ) = 0 ) -> E. x e. A ( C ` x ) = 0 ) $=
    ( cr cpw wcel wf wa wceq cv cfv cc0 wrex simpr vm wb vk id fveq2d eqeq1d cbvrexvw bitr4i a1i simpl syl eqcomd fveq1d rexbidva bitrd mpbid ) BEFZGZBECHZIZBEDHZIZDCJZIZAKZCLZMJZABNZIZVCUTDLZMJZABNZUSVCOVDVCPKZDLZMJZPBNZVGVDVCVHCLZMJZPBNZVKVCVNQVDVCRKZCLZMJZRBNVNVBVQARBUTVOJZVAVPMVRUTVOCVRSZTUAUBVMVQPRBVHVOJZVLVPMVTVHVOCVTSZTUAUBUCUDVDVMVJPBVDVHBGZIZVLVIMWCVHCDWCVDCDJVDWBUEVDDCVDUSURUSVCUEUQUROUFUGUFUHUAUIUJVKVGQVDVKVODLZMJZRBNVGVJWEPRBVTVIWDMVTVHVODWATUAUBVFWEARBVRVEWDMVRUTVODVSTUAUBUCUDUJUK $.
$}
