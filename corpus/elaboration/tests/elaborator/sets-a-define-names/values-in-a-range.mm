$( tests/elaborator/sets-a-define-names/values-in-a-range, elaborated from tests/elaborator/sets-a-define-names.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.elaborator.sets-a-define-names.values-in-a-range $p |- ( ( ( ( A e. NN /\ B e. NN ) /\ C : ( 1 ... A ) --> ( 1 ... B ) ) /\ D e. ( 1 ... A ) ) -> ( C ` D ) <_ ( C ` D ) ) $=
    ( cn wcel wa c1 cfz co wf cfv cr simpl simpr syl ffvelcdm syl2anc elfznn nnre leidd ) AEFZBEFZGZHAIJZHBIJZCKZGZDUEFZGZDCLZUJUKEFZUKMFUJUKUFFZULUJUGUIUMUJUHUGUHUINUDUGOPUHUIOUEUFDCQRUKBSPUKTPUA $.
$}
