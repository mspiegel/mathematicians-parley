$( tests/notations/matrices/an-entry-is-a-number, elaborated from tests/notations/matrices.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/definitions.mm $]

${
  tests.notations.matrices.an-entry-is-a-number $p |- ( ( ( A e. NN /\ B e. ( RR ^m ( ( 1 ... A ) X. ( 1 ... A ) ) ) ) /\ C e. ( 1 ... A ) ) -> ( ( C B C ) + ( C B C ) ) = ( 2 x. ( C B C ) ) ) $=
    ( cn wcel cr c1 cfz co cxp cmap wa caddc c2 cexp cmul cc wceq wf simpl simpr syl elmapi fovcdmd recn exp1 eqcomd cn0 1nn0 a1i expcld mullid eqtrd oveq12d eqidd ax-1cn adddir syl3anc 1p1e2 oveq1d 2cn mulridi jca mul4 eqtr4d ) ADEZBFGAHIZVGJZKIZEZLZCVGEZLZCCBIZVNMIZNVNGOIZPIZNVNPIZVMVOGVPPIZVSMIZVQVMVNVSVNVSMVMVNVPVSVMVPVNVMVNQEZVPVNRZVMVNFEZWAVMCCFVGVGBVMVJVHFBSZVMVKVJVKVLTZVFVJUAZUBZBFVHUCZUBZVKVLUAZWJUDZVNUEZUBZVNUFZUBZUGZVMVSVPVMVPQEZVSVPRZVMVNGWMGUHEZVMUIUJZUKZVPULZUBZUGZUMZXEUNVMVTVTVQVMVTUOVMVTGGMIZVPPIZVQVMXGVTVMGQEZXHWQXGVTRXHVMUPUJZXIXAGGVPUQURUGVMXFNVPPXFNRVMUSUJUTUMUMUMVMVRNGPIZVSPIZVQVMNXJVNVSPVMXJNXJNRZVMNVAVBZUJZUGXEUNVMXKXKVQVMNQEZXHLZXHWQLZLXKXKRVMXPXQVMXOXHXOVMVAUJXIVCVMXHWQXIXAVCVCNGGVPVDUBVMXJNVSVPPXNXCUNUMUMVE $.
$}
