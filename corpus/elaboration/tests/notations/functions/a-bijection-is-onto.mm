$( tests/notations/functions/a-bijection-is-onto, elaborated from tests/notations/functions.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.notations.functions.a-bijection-is-onto $p |- ( ( ( A e. _V /\ B e. _V ) /\ ( C : A --> B /\ C : A -1-1-onto-> B ) ) -> C : A -onto-> B ) $=
    ( cvv wcel wa wf wf1o wf1 wfo simpr syl wb df-f1o a1i mpbid simprd ) ADEZBDEZFZABCGZABCHZFZFZABCIZABCJZUDUBUEUFFZUDUCUBTUCKUAUBKLUBUGMUDABCNOPQ $.
$}
