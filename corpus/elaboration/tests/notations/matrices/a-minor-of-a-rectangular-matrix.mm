$( tests/notations/matrices/a-minor-of-a-rectangular-matrix, elaborated from tests/notations/matrices.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/definitions.mm $]

${
  tests.notations.matrices.a-minor-of-a-rectangular-matrix $p |- ( ( ( ( ( ( ( A e. NN /\ B e. NN ) /\ C e. ( RR ^m ( ( 1 ... ( A + 1 ) ) X. ( 1 ... ( B + 1 ) ) ) ) ) /\ D e. ( RR ^m ( ( 1 ... A ) X. ( 1 ... B ) ) ) ) /\ E e. ( 1 ... ( A + 1 ) ) ) /\ F e. ( 1 ... ( B + 1 ) ) ) /\ D = ( E ( subMat1 ` C ) F ) ) -> ( E ( subMat1 ` C ) F ) = D ) $=
    ( cn wcel wa cr c1 caddc co cfz cxp cmap csmat cfv wceq simpr wb eqcom a1i bicomd mpbid ) AGHZBGHZIZCJKAKLMZNMZKBKLMZNMZOZPMZHZIZDJKANMZKBNMZOZPMZHZIZEUJHZIZFULHZIZDEFCQRZMZSZIZVIVHDSZVFVITVJVKVIVKVIUAVJVHDUBUCUDUE $.
$}
