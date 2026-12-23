$( tests/elaborator/matrix-membership/a-function-value-alone, elaborated from tests/elaborator/matrix-membership.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.elaborator.matrix-membership.a-function-value-alone $p |- ( ( ( A e. NN /\ B : ( 0 ... A ) --> ( CC ^m ( ( 1 ... A ) X. ( 1 ... A ) ) ) ) /\ C e. ( 0 ... A ) ) -> ( B ` C ) e. ( CC ^m ( ( 1 ... A ) X. ( 1 ... A ) ) ) ) $=
    ( cn wcel cc0 cfz co cc c1 cxp cmap wf wa cfv simpl simpr syl id simprd ffvelcdm syl2anc ) ADEZFAGHZIJAGHZUEKZLHZBMZNZCUDEZNZUHUJCBOUGEUKUIUHUIUJPUCUHQRUKUIUJUKSTUDUGCBUAUB $.
$}
