$( tests/elaborator/a-range-a-function-is-typed-over/a-range-a-function-is-typed-over, elaborated from tests/elaborator/a-range-a-function-is-typed-over.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.elaborator.a-range-a-function-is-typed-over.a-range-a-function-is-typed-over $p |- ( ( ( A e. NN /\ B : ( 1 ... A ) --> RR ) /\ C e. ( 1 ... A ) ) -> ( B ` C ) e. RR ) $=
    ( cn wcel c1 cfz co cr wf wa cfv simpl simpr syl jca ffvelcdm ) ADEZFAGHZIBJZKZCSEZKZTUBKCBLIEUCTUBUCUATUAUBMRTNOUAUBNPSICBQO $.
$}
