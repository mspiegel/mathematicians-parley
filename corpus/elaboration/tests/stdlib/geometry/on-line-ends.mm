$( tests/stdlib/geometry/on-line-ends, elaborated from tests/stdlib/geometry.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/proved.mm $]

${
  tests.stdlib.geometry.on-line-ends $p |- ( ( ( A e. CC /\ B e. CC ) /\ -. A = B ) -> ( ( A = B \/ ( ( A - A ) / ( B - A ) ) e. RR ) /\ ( A = B \/ ( ( B - A ) / ( B - A ) ) e. RR ) ) ) $=
    ( cc wcel wa wceq wn cmin co cdiv cr wo simpl id syl simpr jca gonends1 gonends2 ) ACDZBCDZEZABFZGZEZUCAAHIZBAHIZJIZKDZLZUCUGUGJIZKDZLZUEUBUJUETUAUEUBTUBUDMZUBTTTUAMZTNZOZOZUEUBUAUNTUAPZOZQZABROUEUBUMVAABSOQ $.
$}
