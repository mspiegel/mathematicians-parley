$( tests/elaborator/inequality-rows/an-equation-read-as-an-order, elaborated from tests/elaborator/inequality-rows.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/definitions.mm $]

${
  tests.elaborator.inequality-rows.an-equation-read-as-an-order $p |- ( ( ( A e. RR /\ B e. RR ) /\ B = A ) -> A <_ B ) $=
    ( cr wcel wa wceq simpl id syl simpr eqcomd eqled ) ACDZBCDZEZBAFZEZABQOMOPGOMMMNGMHIIQBAOPJKL $.
$}
