$( tests/stdlib/sets/separation, elaborated from tests/stdlib/sets.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  $d m t x $.
  $d A m t x $.
  $d B m t x $.
  tests.stdlib.sets.separation $p |- ( ( ( A e. _V /\ A e. _V ) /\ B e. _V ) -> { x e. A | -. x e. B } e. _V ) $=
    ( cvv wcel wa vt cv wn crab simpl simpr syl rabexg wb vm wceq id eleq1d notbid cbvrabv eleq1i bitr4i a1i mpbid ) BDEZUFFZCDEZFZGHZCEZIZGBJZDEZAHZCEZIZABJZDEZUIUFUNUIUGUFUGUHKUFUFLMULGBDNMUNUSOUIUNPHZCEZIZPBJZDEUSUMVCDULVBGPBUJUTQZUKVAVDUJUTCVDRSTUAUBURVCDUQVBAPBUOUTQZUPVAVEUOUTCVERSTUAUBUCUDUE $.
$}
