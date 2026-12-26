$( tests/elaborator/the-domain-of-a-function/the-domain-of-a-function-from-its-type, elaborated from tests/elaborator/the-domain-of-a-function.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.elaborator.the-domain-of-a-function.the-domain-of-a-function-from-its-type $p |- ( ( A e. ~P RR /\ B : A --> RR ) -> dom B = A ) $=
    ( cr cpw wcel wf wa cdm wceq simpr fdm syl ) ACDZEZACBFZGOBHAINOJACBKL $.
$}
