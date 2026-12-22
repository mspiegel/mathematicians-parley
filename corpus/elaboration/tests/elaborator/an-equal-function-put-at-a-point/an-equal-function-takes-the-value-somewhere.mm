$( tests/elaborator/an-equal-function-put-at-a-point/an-equal-function-takes-the-value-somewhere, elaborated from tests/elaborator/an-equal-function-put-at-a-point.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/definitions.mm $]

${
  $d k m x $.
  $d A k m x $.
  $d B k m x $.
  $d C k m x $.
  tests.elaborator.an-equal-function-put-at-a-point.an-equal-function-takes-the-value-somewhere $p |- ( ( ( ( ( A e. ~P RR /\ B : A --> RR ) /\ C : A --> RR ) /\ C = B ) /\ E. x e. A ( B ` x ) = 0 ) -> E. x e. A ( C ` x ) = 0 ) $=
    ( cr cpw wcel wf wa wceq cv cfv cc0 wrex simpr vm wb vk id fveq2d eqeq1d cbvrexvw bitr4i a1i simpl syl eqcomd fveq1d rexbidva bitrd mpbid ) BEFZGZBECHZIZBEDHZIZDCJZIZAKZCLZMJZABNZIZVCUTDLZMJZABNZUSVCOVDVCPKZDLZMJZPBNZVGVDVCVHCLZMJZPBNZVKVCVNQVDVCRKZCLZMJZRBNVNVBVQARBUTVOJZVAVPMVRUTVOCVRSZTUAUBVMVQPRBVHVOJZVLVPMVTVHVOCVTSZTUAUBUCUDVDVMVJPBVDVHBGZIZVLVIMWCVHCDWCVDCDJVDWBUEVDDCVDUSURUSVCUEUQUROUFUGUFUHUAUIUJVKVGQVDVKVODLZMJZRBNVGVJWEPRBVTVIWDMVTVHVODWATUAUBVFWEARBVRVEWDMVRUTVODVSTUAUBUCUDUJUK $.
$}
