$( tests/stdlib/matrices/a-determinant-of-the-identity-with-a-column-replaced, elaborated from tests/stdlib/matrices.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/proved.mm $]

${
  $d A u $.
  $d B u $.
  $d C u $.
  tests.stdlib.matrices.a-determinant-of-the-identity-with-a-column-replaced $p |- ( ( ( A e. NN /\ B e. ( RR ^m ( ( 1 ... A ) X. ( 1 ... 1 ) ) ) ) /\ C e. ( 1 ... A ) ) -> ( ( ( 1 ... A ) maDet CCfld ) ` ( ( ( 1r ` ( ( 1 ... A ) Mat RRfld ) ) ( ( 1 ... A ) matRepV CCfld ) ( u e. ( 1 ... A ) |-> ( u B 1 ) ) ) ` C ) ) = ( C B 1 ) ) $=
    ( cn wcel cr c1 cfz co cxp cmap wa crefld cmat cur cfv cv cmpt ccnfld cmatrepV cmdat wceq simpr cc wi wss gmrcmapss a1i simpl syl sseldd id gccramer1 mpd ) BEFZCGHBIJZHHIJZKZLJZFZMZDUQFZMZVCDUQNOJZPQZAUQARZHCJZSZUQTUAJZJZQZUQTUBJZQZDHCJZUCZVBVCUDVDCUEUSLJZFZVCVPUFZVDUTVQCUTVQUGVDUSUHUIVDVBVAVBVCUJZUPVAUDUKULVDUPVRVSUFVDVBUPVTVBUPUPUPVAUJUPUMUKUKADBCUNUKUOUO $.
$}
