$( tests/stdlib/derivatives/a-derivative-on-a-part-is-real, elaborated from tests/stdlib/derivatives.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/derivatives/derivative-real-on.mm $]

${
  $d c i j k m p x $.
  $d A c i j k m p x $.
  $d B c i j k m p x $.
  $d C c i j k m p x $.
  $d D c i j k m p x $.
  tests.stdlib.derivatives.a-derivative-on-a-part-is-real $p |- ( ( ( ( ( A e. ~P RR /\ B : A --> RR ) /\ C e. ~P A ) /\ A. c e. C E. j e. RR A. k e. RR ( 0 < k -> E. m e. RR ( ( 0 < m /\ ( ( c - m ) (,) ( c + m ) ) C_ dom B ) /\ A. x e. RR ( ( 0 < ( abs ` ( x - c ) ) /\ ( abs ` ( x - c ) ) < m ) -> ( abs ` ( ( ( ( B ` x ) - ( B ` c ) ) / ( x - c ) ) - j ) ) < k ) ) ) ) /\ D e. C ) -> ( ( p e. { c e. RR | E. j e. RR A. k e. RR ( 0 < k -> E. m e. RR ( ( 0 < m /\ ( ( c - m ) (,) ( c + m ) ) C_ dom B ) /\ A. x e. RR ( ( 0 < ( abs ` ( x - c ) ) /\ ( abs ` ( x - c ) ) < m ) -> ( abs ` ( ( ( ( B ` x ) - ( B ` c ) ) / ( x - c ) ) - j ) ) < k ) ) ) } |-> ( iota_ i e. RR A. k e. RR ( 0 < k -> E. m e. RR ( ( 0 < m /\ ( ( p - m ) (,) ( p + m ) ) C_ dom B ) /\ A. x e. RR ( ( 0 < ( abs ` ( x - p ) ) /\ ( abs ` ( x - p ) ) < m ) -> ( abs ` ( ( ( ( B ` x ) - ( B ` p ) ) / ( x - p ) ) - i ) ) < k ) ) ) ) ) ` D ) e. RR ) $=
    ( cr cpw wcel wf wa cc0 cv clt wbr cmin co caddc cioo cdm wss cabs cfv cdiv wi wral wrex crab crio cmpt simpl id syl simpr jca stdlib.derivatives.derivative-real-on ) BLMZNZBLCOZPZDBMZNZPZQHRZSTZQIRZSTZKRZVKUAUBZVMVKUCUBZUDUBZCUEZUFZPZQARZVMUAUBZUGUHZSTZWBVKSTZPZVTCUHZVMCUHZUAUBZWAUIUBZGRZUAUBZUGUHZVISTZUJZALUKZPZILULZUJZHLUKZGLULZKDUKZPZEDNZPZXDEJWTKLUMVJVLJRZVKUAUBXEVKUCUBUDUBVQUFPQVTXEUAUBZUGUHZSTXGVKSTPWFXECUHUAUBXFUIUBFRUAUBUGUHVISTUJALUKPILULUJHLUKFLUNUOUHLNXDXBXCXDVHXAXDVEVGXDVCVDXDXBVCXBXCUPZXBVHVCVHXAUPZVHVEVCVEVGUPZVEVCVCVCVDUPVCUQURURURURXDXBVDXHXBVHVDXIVHVEVDXJVCVDUSURURURUTXDXBVGXHXBVHVGXIVEVGUSURURUTXDXBXAXHVHXAUSURUTXBXCUSUTABCDEFGHIJKVAUR $.
$}
