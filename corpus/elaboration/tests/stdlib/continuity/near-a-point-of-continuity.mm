$( tests/stdlib/continuity/near-a-point-of-continuity, elaborated from tests/stdlib/continuity.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/continuity/continuous-at-epsilon.mm $]

${
  $d j k m p q r x y $.
  $d A j k m p q r x y $.
  $d B j k m p q r x y $.
  $d C j k m p q r x y $.
  tests.stdlib.continuity.near-a-point-of-continuity $p |- ( ( ( ( A e. ~P RR /\ B : A --> RR ) /\ C e. RR ) /\ ( C e. dom B /\ A. k e. RR ( 0 < k -> E. m e. RR ( ( 0 < m /\ ( ( ( C - m ) (,) ( C + m ) ) \ { C } ) C_ dom B ) /\ A. x e. RR ( ( 0 < ( abs ` ( x - C ) ) /\ ( abs ` ( x - C ) ) < m ) -> ( abs ` ( ( B ` x ) - ( B ` C ) ) ) < k ) ) ) ) ) -> A. j e. RR ( 0 < j -> E. p e. RR ( 0 < p /\ A. y e. A ( ( abs ` ( y - C ) ) < p -> ( abs ` ( ( B ` y ) - ( B ` C ) ) ) < j ) ) ) ) $=
    ( cr cpw wcel wf wa cdm cc0 cv clt wbr cmin co caddc cioo csn cdif wss cabs cfv wi wral wrex vq simpl id syl simpr jca stdlib.continuity.continuous-at-epsilon wb vr wceq oveq1d fveq2d breq1d imbi12d cbvralvw anbi2i rexbii imbi2i ralbii bitri a1i mpbid ) CJKZLZCJDMZNZEJLZNZEDOZLZPGQZRSZPHQZRSZEWDTUAZEWDUBUAZUCUAZEUDZUEZVTUFZNZPAQZETUAZUGUHZRSZWOWDRSZNZWMDUHZEDUHZTUAZUGUHZWBRSZUIZAJUJZNZHJUKZUIZGJUJZNZNZPFQZRSZPIQZRSZULQZETUAZUGUHZXNRSZXPDUHZWTTUAZUGUHZXLRSZUIZULCUJZNZIJUKZUIZFJUJZXMXOBQZETUAZUGUHZXNRSZYJDUHZWTTUAZUGUHZXLRSZUIZBCUJZNZIJUKZUIZFJUJZXKXKYIXKVSXJXKVQVRXKVOVPXKVSVOVSXJUMZVSVQVOVQVRUMZVQVOVOVOVPUMVOUNUOUOUOXKVSVPUUDVSVQVPUUEVOVPUPUOUOUQXKVSVRUUDVQVRUPUOUQVSXJUPUQACDEFGHULIURUOYIUUCUSXKYIXMXOUTQZETUAZUGUHZXNRSZUUFDUHZWTTUAZUGUHZXLRSZUIZUTCUJZNZIJUKZUIZFJUJUUCYHUURFJYGUUQXMYFUUPIJYEUUOXOYDUUNULUTCXPUUFVAZXSUUIYCUUMUUSXRUUHXNRUUSXQUUGUGUUSXPUUFETUUSUNZVBVCVDUUSYBUULXLRUUSYAUUKUGUUSXTUUJWTTUUSXPUUFDUUTVCVBVCVDVEVFVGVHVIVJUURUUBFJUUQUUAXMUUPYTIJUUOYSXOUUNYRUTBCUUFYJVAZUUIYMUUMYQUVAUUHYLXNRUVAUUGYKUGUVAUUFYJETUVAUNZVBVCVDUVAUULYPXLRUVAUUKYOUGUVAUUJYNWTTUVAUUFYJDUVBVCVBVCVDVEVFVGVHVIVJVKVLVM $.
$}
