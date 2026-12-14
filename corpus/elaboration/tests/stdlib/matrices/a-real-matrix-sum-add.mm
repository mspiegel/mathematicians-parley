$( tests/stdlib/matrices/a-real-matrix-sum-add, elaborated from tests/stdlib/matrices.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/proved.mm $]

${
  $d A k $.
  $d B k $.
  $d C k $.
  $d D k $.
  $d E k $.
  tests.stdlib.matrices.a-real-matrix-sum-add $p |- ( ( ( ( ( A e. NN /\ B e. ZZ ) /\ C e. ZZ ) /\ D : ( B ... C ) --> ( RR ^m ( ( 1 ... A ) X. ( 1 ... A ) ) ) ) /\ E : ( B ... C ) --> ( RR ^m ( ( 1 ... A ) X. ( 1 ... A ) ) ) ) -> ( ( ( 1 ... A ) Mat CCfld ) gsum ( k e. ( B ... C ) |-> ( ( D ` k ) oF + ( E ` k ) ) ) ) = ( ( ( ( 1 ... A ) Mat CCfld ) gsum ( k e. ( B ... C ) |-> ( D ` k ) ) ) oF + ( ( ( 1 ... A ) Mat CCfld ) gsum ( k e. ( B ... C ) |-> ( E ` k ) ) ) ) ) $=
    ( cn wcel cz wa cfz co cr c1 cxp cmap wf cv cfv cfn fzfi a1i cc simpl simpr syl wss gmrcmapss fssd ffvelcdmda gmcsumadd ) AGHZBIHZJZCIHZJZBCKLZMNAKLZUROZPLZDQZJZUQUTFQZJZUQERZDSVEFSEURURTHVDNAUAUBUQTHVDBCUAUBVDUQUCUSPLZVEDVDUQUTVFDVDVBVAVBVCUDUPVAUEUFUTVFUGZVDUSUHZUBZUIUJVDUQVFVEFVDUQUTVFFVBVCUEVIUIUJUK $.
$}
