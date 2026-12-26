$( tests/elaborator/a-function-type-widened/a-function-type-widened, elaborated from tests/elaborator/a-function-type-widened.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  $d A k $.
  $d B k $.
  tests.elaborator.a-function-type-widened.a-function-type-widened $p |- ( ( A e. NN /\ B : ( 1 ... A ) --> NN ) -> prod_ k e. ( 1 ... A ) ( B ` k ) e. RR ) $=
    ( cn wcel c1 cfz co wf wa cv cfv cfn fzfi a1i cr simpr wss nnssre fssd ffvelcdmda fprodrecl ) ADEZFAGHZDBIZJZUDCKZBLCUDMEUFFANOUFUDPUGBUFUDDPBUCUEQDPRUFSOTUAUB $.
$}
