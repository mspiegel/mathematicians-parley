$( tests/elaborator/a-claims-letter-already-introduced/a-sum-with-every-number, elaborated from tests/elaborator/a-claims-letter-already-introduced.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  $d A x $.
  $d B x $.
  tests.elaborator.a-claims-letter-already-introduced.a-sum-with-every-number $p |- ( ( A e. NN /\ B e. ( 1 ... A ) ) -> A. x e. NN ( x + B ) e. NN ) $=
    ( cn wcel c1 cfz co wa cv caddc simpr simpl syl elfznn nnaddcld ralrimiva ) BDEZCFBGHZEZIZAJZCKHDEADUAUBDEZIZUBCUAUCLUDTCDEUDUATUAUCMRTLNCBONPQ $.
$}
