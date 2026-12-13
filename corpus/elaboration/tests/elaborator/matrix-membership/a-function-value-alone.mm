$( tests/elaborator/matrix-membership/a-function-value-alone, elaborated from tests/elaborator/matrix-membership.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/definitions.mm $]

${
  tests.elaborator.matrix-membership.a-function-value-alone $p |- ( ( ( A e. NN /\ B : ( 0 ... A ) --> ( CC ^m ( ( 1 ... A ) X. ( 1 ... A ) ) ) ) /\ C e. ( 0 ... A ) ) -> ( B ` C ) e. ( CC ^m ( ( 1 ... A ) X. ( 1 ... A ) ) ) ) $=
    ( cn wcel cc0 cfz co cc c1 cxp cmap wf wa cfv simpl simpr syl id simprd ffvelcdm syl2anc ) ADEZFAGHZIJAGHZUEKZLHZBMZNZCUDEZNZUHUJCBOUGEUKUIUHUIUJPUCUHQRUKUIUJUKSTUDUGCBUAUB $.
$}
