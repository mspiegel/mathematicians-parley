$( tests/elaborator/the-letter-i-of-a-define/limit-at-a-point-i, elaborated from tests/elaborator/the-letter-i-of-a-define.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  $d k m x $.
  $d A k m x $.
  tests.elaborator.the-letter-i-of-a-define.limit-at-a-point-i $p |- ( ( A : RR --> RR /\ A. k e. RR ( 0 < k -> E. m e. RR ( ( 0 < m /\ ( ( ( 5 - m ) (,) ( 5 + m ) ) \ { 5 } ) C_ dom A ) /\ A. x e. RR ( ( 0 < ( abs ` ( x - 5 ) ) /\ ( abs ` ( x - 5 ) ) < m ) -> ( abs ` ( ( A ` x ) - 7 ) ) < k ) ) ) ) -> A. k e. RR ( 0 < k -> E. m e. RR ( ( 0 < m /\ ( ( ( 5 - m ) (,) ( 5 + m ) ) \ { 5 } ) C_ dom A ) /\ A. x e. RR ( ( 0 < ( abs ` ( x - 5 ) ) /\ ( abs ` ( x - 5 ) ) < m ) -> ( abs ` ( ( A ` x ) - 7 ) ) < k ) ) ) ) $=
    ( cr wf cc0 cv clt wbr c5 cmin co caddc cioo csn cdif cdm wss wa cabs cfv c7 wi wral wrex simpr ) EEBFGCHZIJGDHZIJKUILMKUINMOMKPQBRSTGAHZKLMZUAUBZIJULUIIJTUJBUBUCLMUAUBUHIJUDAEUETDEUFUDCEUEUG $.
$}
