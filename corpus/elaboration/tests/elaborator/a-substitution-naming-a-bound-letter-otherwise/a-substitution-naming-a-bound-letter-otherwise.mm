$( tests/elaborator/a-substitution-naming-a-bound-letter-otherwise/a-substitution-naming-a-bound-letter-otherwise, elaborated from tests/elaborator/a-substitution-naming-a-bound-letter-otherwise.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  $d j k p x $.
  $d A j k p x $.
  $d B j k p x $.
  $d C j k p x $.
  $d D j k p x $.
  tests.elaborator.a-substitution-naming-a-bound-letter-otherwise.a-substitution-naming-a-bound-letter-otherwise $p |- ( ( ( ( ( ( A e. NN /\ B e. ZZ ) /\ C e. NN0 ) /\ D e. NN0 ) /\ C = D ) /\ 7 || ( prod_ x e. ( 1 ... A ) x - ( B ^ C ) ) ) -> 7 || ( prod_ k e. ( 1 ... A ) k - ( B ^ D ) ) ) $=
    ( cn wcel cz wa cn0 wceq c7 c1 cfz co cv cprod cexp cmin cdvds wbr simpr vj vp id cbvprodv eqtr4i a1i eqidd eqtrd simpl syl oveq2d oveq12d breq2d mpbid ) BGHZCIHZJZDKHZJZEKHZJZDELZJZMNBOPZAQZARZCDSPZTPZUAUBZJZVLMVGFQZFRZCESPZTPZUAUBVFVLUCVMVKVQMUAVMVIVOVJVPTVMVIVGUDQZUDRZVOVMVIVSVSVIVSLVMVIVGUEQZUERZVSVGVHVTAUEVHVTLUFUGVGVRVTUDUEVRVTLZUFZUGZUHUIVMVSUJUKVSVOLVMVSWAVOWDVGVNVTFUEVNVTLUFUGUHUIUKVMDECSVMVFVEVFVLULVDVEUCUMUNUOUPUQ $.
$}
