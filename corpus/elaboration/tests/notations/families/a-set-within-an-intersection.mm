$( tests/notations/families/a-set-within-an-intersection, elaborated from tests/notations/families.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  $d A m $.
  $d B m $.
  tests.notations.families.a-set-within-an-intersection $p |- ( ( ( A e. _V /\ B e. _V ) /\ A. m e. A B C_ m ) -> B C_ |^|_ m e. A m ) $=
    ( cvv wcel wa cv wss wral ciin simpr ssiin sylibr ) ADEZBDEZFZBCGZHZCAIZFSBCAQJHPSKCAQBLM $.
$}
