$( tests/elaborator/matrix-membership/a-matrix-built-from-matrices, elaborated from tests/elaborator/matrix-membership.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/proved.mm $]

${
  tests.elaborator.matrix-membership.a-matrix-built-from-matrices $p |- ( ( ( ( A e. NN /\ B e. ( CC ^m ( ( 1 ... A ) X. ( 1 ... A ) ) ) ) /\ C : ( 0 ... A ) --> ( CC ^m ( ( 1 ... A ) X. ( 1 ... A ) ) ) ) /\ D e. ( 0 ... A ) ) -> ( ( B ( CCfld maMul <. ( 1 ... A ) , ( 1 ... A ) , ( 1 ... A ) >. ) ( C ` D ) ) oF - ( ( ( ( 1 ... A ) X. ( 1 ... A ) ) X. { 2 } ) oF x. B ) ) e. ( CC ^m ( ( 1 ... A ) X. ( 1 ... A ) ) ) ) $=
    ( cn wcel cc c1 cfz co cxp cmap wa cc0 wf cfv ccnfld cotp cmmul c2 csn cmul cof cfn fzfid xpfi syl2anc simpl simpr syl id simprd ffvelcdm gmcamuclr 2cn a1i gmcofmulcl gmcofsubcl ) AEFZBGHAIJZUTKZLJZFZMZNAIJZVBCOZMZDVEFZMZVABDCPZQUTUTUTRSJJVATUAKBUBUCJVIUTUDFZVKVAUDFZVIHAUEZVMUTUTUFZUGZVIUTUTUTBVJVMVMVMVIVGVCVGVHUHZVGVDVCVDVFUHZUSVCUIZUJZUJZVIVFVHVJVBFVIVGVFVPVDVFUIUJVIVGVHVIUKULVEVBDCUMUGUNVIVATBVOTGFVIUOUPVTUQUR $.
$}
