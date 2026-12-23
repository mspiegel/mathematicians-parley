$( tests/stdlib/matrices/a-real-matrix-sum-last, elaborated from tests/stdlib/matrices.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/proved.mm $]

${
  $d A k $.
  $d B k $.
  $d C k $.
  tests.stdlib.matrices.a-real-matrix-sum-last $p |- ( ( ( A e. NN /\ B e. NN ) /\ C : ( 0 ... B ) --> ( RR ^m ( ( 1 ... A ) X. ( 1 ... A ) ) ) ) -> ( ( ( 1 ... A ) Mat CCfld ) gsum ( k e. ( 0 ... B ) |-> ( C ` k ) ) ) = ( ( ( ( 1 ... A ) Mat CCfld ) gsum ( k e. ( 0 ... ( B - 1 ) ) |-> ( C ` k ) ) ) oF + ( C ` B ) ) ) $=
    ( cn wcel wa cc0 cfz co cr c1 cxp cmap wf cv cfv cfn fzfi a1i simpl simpr syl cc wss gmrcmapss fssd ffvelcdmda wceq id fveq2d gmcsumlast ) AEFZBEFZGZHBIJZKLAIJZUQMZNJZCOZGZBDPZCQBCQDUQUQRFVALASTVAUOUNUOUTUAUMUNUBUCVAUPUDURNJZVBCVAUPUSVCCUOUTUBUSVCUEVAURUFTUGUHVBBUIZVBBCVDUJUKUL $.
$}
