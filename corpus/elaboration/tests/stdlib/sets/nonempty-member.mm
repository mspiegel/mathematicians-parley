$( tests/stdlib/sets/nonempty-member, elaborated from tests/stdlib/sets.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  $d A a $.
  tests.stdlib.sets.nonempty-member $p |- ( ( A e. _V /\ -. A = (/) ) -> E. a e. A T. ) $=
    ( cvv wcel c0 wceq wn wa cv wex wtru wrex wne simpr wb df-ne a1i mpbird n0 sylib rextru mpbid ) ACDZAEFZGZHZBIZADZBJZKBALZUFAEMZUIUFUKUEUCUENUKUEOUFAEPQRBASTUIUJOUFBAUAQUB $.
$}
