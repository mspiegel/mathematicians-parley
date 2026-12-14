$( tests/stdlib/matrices/a-real-matrix-sum-last, elaborated from tests/stdlib/matrices.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/proved.mm $]

${
  $d A k $.
  $d B k $.
  $d C k $.
  tests.stdlib.matrices.a-real-matrix-sum-last $p |- ( ( ( A e. NN /\ B e. NN ) /\ C : ( 0 ... B ) --> ( RR ^m ( ( 1 ... A ) X. ( 1 ... A ) ) ) ) -> ( ( ( 1 ... A ) Mat CCfld ) gsum ( k e. ( 0 ... B ) |-> ( C ` k ) ) ) = ( ( ( ( 1 ... A ) Mat CCfld ) gsum ( k e. ( 0 ... ( B - 1 ) ) |-> ( C ` k ) ) ) oF + ( C ` B ) ) ) $=
    ( cn wcel wa cc0 cfz co cr c1 cxp cmap wf cv cfv cfn fzfi a1i simpl simpr syl cc wss gmrcmapss fssd ffvelcdmda wceq id fveq2d gmcsumlast ) AEFZBEFZGZHBIJZKLAIJZUQMZNJZCOZGZBDPZCQBCQDUQUQRFVALASTVAUOUNUOUTUAUMUNUBUCVAUPUDURNJZVBCVAUPUSVCCUOUTUBUSVCUEVAURUFTUGUHVBBUIZVBBCVDUJUKUL $.
$}
