$( tests/stdlib/matrices/a-determinant-of-the-identity-with-a-column-replaced, elaborated from tests/stdlib/matrices.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/proved.mm $]

${
  $d A u $.
  $d B u $.
  $d C u $.
  tests.stdlib.matrices.a-determinant-of-the-identity-with-a-column-replaced $p |- ( ( ( A e. NN /\ B e. ( RR ^m ( ( 1 ... A ) X. ( 1 ... 1 ) ) ) ) /\ C e. ( 1 ... A ) ) -> ( ( ( 1 ... A ) maDet CCfld ) ` ( ( ( 1r ` ( ( 1 ... A ) Mat RRfld ) ) ( ( 1 ... A ) matRepV CCfld ) ( u e. ( 1 ... A ) |-> ( u B 1 ) ) ) ` C ) ) = ( C B 1 ) ) $=
    ( cn wcel cr c1 cfz co cxp cmap wa crefld cmat cur cfv cv cmpt ccnfld cmatrepV cmdat wceq simpr cc wi wss gmrcmapss a1i simpl syl sseldd id gccramer1 mpd ) BEFZCGHBIJZHHIJZKZLJZFZMZDUQFZMZVCDUQNOJZPQZAUQARZHCJZSZUQTUAJZJZQZUQTUBJZQZDHCJZUCZVBVCUDVDCUEUSLJZFZVCVPUFZVDUTVQCUTVQUGVDUSUHUIVDVBVAVBVCUJZUPVAUDUKULVDUPVRVSUFVDVBUPVTVBUPUPUPVAUJUPUMUKUKADBCUNUKUOUO $.
$}
