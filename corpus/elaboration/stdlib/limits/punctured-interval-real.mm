$( stdlib/limits/punctured-interval-real, elaborated from corpus/stdlib/limits.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  stdlib.limits.punctured-interval-real $p |- ( ( ( A : RR --> RR /\ B e. RR ) /\ C e. RR ) -> ( ( ( B - C ) (,) ( B + C ) ) \ { B } ) C_ dom A ) $=
    ( cr wf wcel wa cmin co caddc cioo csn cdif wss cdm difss a1i ioossre jca sstr syl wceq simpl id fdm eqcomd sseq2d mpbid ) DDAEZBDFZGZCDFZGZBCHIZBCJIZKIZBLZMZDNZURAOZNUMURUPNZUPDNZGUSUMVAVBVAUMUPUQPQVBUMUNUORQSURUPDTUAUMDUTURUMUTDUMUIUTDUBUMUKUIUKULUCUKUIUIUIUJUCUIUDUAUADDAUEUAUFUGUH $.
$}
