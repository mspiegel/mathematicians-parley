$( tests/stdlib/matrices/a-real-trace-of-a-combination, elaborated from tests/stdlib/matrices.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/proved.mm $]
$[ stdlib/matrices/trace-of-a-combination.mm $]

${
  $d A u $.
  $d B u $.
  $d C u $.
  $d D u $.
  tests.stdlib.matrices.a-real-trace-of-a-combination $p |- ( ( ( ( A e. NN /\ B e. RR ) /\ C e. ( RR ^m ( ( 1 ... A ) X. ( 1 ... A ) ) ) ) /\ D e. ( RR ^m ( ( 1 ... A ) X. ( 1 ... A ) ) ) ) -> sum_ u e. ( 1 ... A ) ( u ( ( ( ( ( 1 ... A ) X. ( 1 ... A ) ) X. { B } ) oF x. C ) oF + D ) u ) = ( ( B x. sum_ u e. ( 1 ... A ) ( u C u ) ) + sum_ u e. ( 1 ... A ) ( u D u ) ) ) $=
    ( cn wcel cr wa c1 cfz co cxp cmap cc cv csn cmul cof caddc csu wceq simpl id syl simpr recn jca simpld simprd gmcress stdlib.matrices.trace-of-a-combination ) BFGZCHGZIZDHJBKLZUPMZNLZGZIZEURGZIZUMCOGZIZDOUQNLZGZIZEVEGZIUPAPZVIUQCQMDRSLETSLLAUACUPVIVIDLAUARLUPVIVIELAUATLUBVBVGVHVBVDVFVBUMVCVBUTUMUTVAUCZUTUOUMUOUSUCZUOUMUMUMUNUCUMUDUEUEUEVBUNVCVBUTUNVJUTUOUNVKUMUNUFUEUECUGUEUHVBUQDVBUOUSVBUTVAVBUDZUIUJUKUHVBUQEVBUTVAVLUJUKUHABCDEULUE $.
$}
