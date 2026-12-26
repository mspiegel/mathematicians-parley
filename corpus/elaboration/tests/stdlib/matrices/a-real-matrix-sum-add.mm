$( tests/stdlib/matrices/a-real-matrix-sum-add, elaborated from tests/stdlib/matrices.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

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
