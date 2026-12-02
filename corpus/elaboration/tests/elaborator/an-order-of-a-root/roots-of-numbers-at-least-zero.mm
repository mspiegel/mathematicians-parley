$( tests/elaborator/an-order-of-a-root/roots-of-numbers-at-least-zero, elaborated from tests/elaborator/an-order-of-a-root.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ tests/elaborator/an-order-of-a-root/roots-said-in-order.mm $]

${
  tests.elaborator.an-order-of-a-root.roots-of-numbers-at-least-zero $p |- ( ( ( ( ( A e. RR /\ B e. RR ) /\ 0 <_ A ) /\ A < B ) /\ 0 <_ B ) -> ( sqrt ` A ) < ( sqrt ` B ) ) $=
    ( cr wcel wa cc0 cle wbr clt csqrt cfv c2 cexp co wceq simpl id syl simpr jca resqrtcl sqrtge0 resqrtth tests.elaborator.an-order-of-a-root.roots-said-in-order ) ACDZBCDZEZFAGHZEZABIHZEZFBGHZEZUGAJKZCDZFUNGHZEZUNLMNZAOZEZEZBJKZCDZFVBGHZEZVBLMNZBOZEZEZUJEUNVBIHUMVIUJUMVAVHUMUGUTUMUEUFUMUKUEUKULPZUKUIUEUIUJPZUIUGUEUGUHPZUGUEUEUEUFPZUEQZRZRZRZRZUMUKUFVJUKUIUFVKUIUGUFVLUEUFSZRZRZRZTUMUQUSUMUOUPUMUEUHEZUOUMUEUHVRUMUKUHVJUKUIUHVKUGUHSZRZRZTZAUARUMWCUPWGAUBRTUMWCUSWGAUCRTTUMVEVGUMVCVDUMUFULEZVCUMUFULWBUKULSZTZBUARUMWHVDWJBUBRTUMWHVGWJBUCRTTUMUKUJVJUIUJSRTABUDR $.
$}
