$( tests/elaborator/the-domain-of-a-function/the-domain-of-a-function-from-its-type, elaborated from tests/elaborator/the-domain-of-a-function.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/definitions.mm $]

${
  tests.elaborator.the-domain-of-a-function.the-domain-of-a-function-from-its-type $p |- ( ( A e. ~P RR /\ B : A --> RR ) -> dom B = A ) $=
    ( cr cpw wcel wf wa cdm wceq simpr fdm syl ) ACDZEZACBFZGOBHAINOJACBKL $.
$}
