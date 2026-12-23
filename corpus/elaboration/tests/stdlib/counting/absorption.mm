$( tests/stdlib/counting/absorption, elaborated from tests/stdlib/counting.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.stdlib.counting.absorption $p |- ( ( A e. NN0 /\ B e. ( 0 ... A ) ) -> ( ( A + 1 ) _C ( B + 1 ) ) = ( ( A _C B ) x. ( ( A + 1 ) / ( B + 1 ) ) ) ) $=
    ( cn0 wcel cc0 cfz co wa c1 caddc cn cbc cdiv cmul wceq simpr elfznn0 syl nn0p1nn bcp1nk jca simprd ) ACDZBEAFGZDZHZBIJGZKDZAIJGZUGLGZABLGZUIUGMGZNGZOZUFUHUNUFBCDZUHUFUEUOUCUEPZBAQRBSRUFUEUNUPBATRUAUB $.
$}
