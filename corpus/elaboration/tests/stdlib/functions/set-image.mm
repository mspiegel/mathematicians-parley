$( tests/stdlib/functions/set-image, elaborated from tests/stdlib/functions.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  $d m s $.
  $d A m s $.
  $d B m s $.
  $d C m s $.
  $d D m s $.
  tests.stdlib.functions.set-image $p |- ( ( ( ( ( A e. _V /\ B e. _V ) /\ C : A --> B ) /\ D e. _V ) /\ D e. ran ( s e. A |-> ( C ` s ) ) ) -> E. s e. A D = ( C ` s ) ) $=
    ( cvv wcel wa wf cv cfv cmpt crn wceq wrex simpr wral wb vm fvex a1i ralrimiva id fveq2d eleq1d cbvralvw sylib eqid elrnmptg syl mpbid ) AFGZBFGZHZABCIZHZDFGZHZDEAEJZCKZLZMZGZHZVCDUTNZEAOZURVCPVDUTFGZEAQZVCVFRVDSJZCKZFGZSAQVHVDVKSAVKVDVIAGHVICTUAUBVKVGSEAVIUSNZVJUTFVLVIUSCVLUCUDUEUFUGEAUTDVAFVAUHUIUJUK $.
$}
