$( tests/elaborator/inequality-rows/an-equation-read-as-an-order, elaborated from tests/elaborator/inequality-rows.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.elaborator.inequality-rows.an-equation-read-as-an-order $p |- ( ( ( A e. RR /\ B e. RR ) /\ B = A ) -> A <_ B ) $=
    ( cr wcel wa wceq simpl id syl simpr eqcomd eqled ) ACDZBCDZEZBAFZEZABQOMOPGOMMMNGMHIIQBAOPJKL $.
$}
