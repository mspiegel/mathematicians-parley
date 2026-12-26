$( tests/elaborator/rationals/a-value-in-the-rationals, elaborated from tests/elaborator/rationals.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.elaborator.rationals.a-value-in-the-rationals $p |- ( ( A e. NN /\ B : NN --> ZZ ) -> ( B ` A ) e. QQ ) $=
    ( cn wcel cz wf wa cfv cq simpr simpl id syl ffvelcdm syl2anc zq ) ACDZCEBFZGZABHZEDZTIDSRQUAQRJSQQQRKQLMCEABNOTPM $.
$}
