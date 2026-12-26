$( tests/elaborator/sequence-limit-define/no-sequence-limit-is-not-a-limit, elaborated from tests/elaborator/sequence-limit-define.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  $d k m n $.
  $d A k m n $.
  $d B k m n $.
  tests.elaborator.sequence-limit-define.no-sequence-limit-is-not-a-limit $p |- ( ( ( A : NN --> RR /\ B e. RR ) /\ -. A. k e. RR ( 0 < k -> E. m e. NN A. n e. NN ( m <_ n -> ( abs ` ( ( A ` n ) - B ) ) < k ) ) ) -> -. A. k e. RR ( 0 < k -> E. m e. NN A. n e. NN ( m <_ n -> ( abs ` ( ( A ` n ) - B ) ) < k ) ) ) $=
    ( cn cr wf wcel wa cc0 cv clt wbr cle cfv cmin co cabs wi wral wrex wn simpr ) FGAHBGIJKCLZMNDLELZONUFAPBQRSPUEMNTEFUADFUBTCGUAUCUD $.
$}
