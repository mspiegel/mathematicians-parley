$( tests/elaborator/matrix-membership/a-real-matrix-among-complex-ones, elaborated from tests/elaborator/matrix-membership.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/proved.mm $]

${
  tests.elaborator.matrix-membership.a-real-matrix-among-complex-ones $p |- ( ( A e. NN /\ B e. ( RR ^m ( ( 1 ... A ) X. ( 1 ... A ) ) ) ) -> ( ( B ( CCfld maMul <. ( 1 ... A ) , ( 1 ... A ) , ( 1 ... A ) >. ) B ) oF - ( ( ( 1 ... A ) maAdju CCfld ) ` B ) ) e. ( CC ^m ( ( 1 ... A ) X. ( 1 ... A ) ) ) ) $=
    ( cn wcel cr c1 cfz co cxp cmap wa ccnfld cotp cmmul cmadu cfv cfn fzfid xpfi syl2anc simpr gmcress gmcamuclr gmcadjcl gmcofsubcl ) ACDZBEFAGHZUGIZJHZDZKZUHBBLUGUGUGMNHHBUGLOHPUKUGQDZULUHQDUKFARZUMUGUGSTUKUGUGUGBBUMUMUMUKUHBUFUJUAZUBZUOUCUKUGBUMUOUDUE $.
$}
