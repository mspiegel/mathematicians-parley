$( stdlib/limits/punctured-interval-real, elaborated from corpus/stdlib/limits.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/definitions.mm $]

${
  stdlib.limits.punctured-interval-real $p |- ( ( ( A : RR --> RR /\ B e. RR ) /\ C e. RR ) -> ( ( ( B - C ) (,) ( B + C ) ) \ { B } ) C_ dom A ) $=
    ( cr wf wcel wa cmin co caddc cioo csn cdif wss cdm difss a1i ioossre jca sstr syl wceq simpl id fdm eqcomd sseq2d mpbid ) DDAEZBDFZGZCDFZGZBCHIZBCJIZKIZBLZMZDNZURAOZNUMURUPNZUPDNZGUSUMVAVBVAUMUPUQPQVBUMUNUORQSURUPDTUAUMDUTURUMUTDUMUIUTDUBUMUKUIUKULUCUKUIUIUIUJUCUIUDUAUADDAUEUAUFUGUH $.
$}
