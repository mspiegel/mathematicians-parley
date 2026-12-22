$( proofs/hammack/limit-unique/limit-unique, elaborated from proofs/hammack/limit-unique.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ proofs/hammack/limit-unique/limit-order.mm $]

${
  $d k m x $.
  $d A k m x $.
  $d B k m x $.
  $d C k m x $.
  $d D k m x $.
  proofs.hammack.limit-unique.limit-unique $p |- ( ( ( ( ( ( A : RR --> RR /\ B e. RR ) /\ C e. RR ) /\ D e. RR ) /\ A. k e. RR ( 0 < k -> E. m e. RR ( ( 0 < m /\ ( ( ( B - m ) (,) ( B + m ) ) \ { B } ) C_ dom A ) /\ A. x e. RR ( ( 0 < ( abs ` ( x - B ) ) /\ ( abs ` ( x - B ) ) < m ) -> ( abs ` ( ( A ` x ) - C ) ) < k ) ) ) ) /\ A. k e. RR ( 0 < k -> E. m e. RR ( ( 0 < m /\ ( ( ( B - m ) (,) ( B + m ) ) \ { B } ) C_ dom A ) /\ A. x e. RR ( ( 0 < ( abs ` ( x - B ) ) /\ ( abs ` ( x - B ) ) < m ) -> ( abs ` ( ( A ` x ) - D ) ) < k ) ) ) ) -> C = D ) $=
    ( cr wf wcel wa cc0 cv clt wbr cmin co caddc cioo csn cdif cdm wss cabs cfv wi wral wrex wceq cle simpl id syl simpr jca proofs.hammack.limit-unique.limit-order wb letri3 syl2anc mpbird ) HHBIZCHJZKZDHJZKZEHJZKZLFMZNOZLGMZNOZCVJPQZCVJRQZSQZCTZUAZBUBZUCZKZLAMZCPQZUDUEZNOZWBVJNOZKZVTBUEZDPQZUDUEZVHNOZUFZAHUGZKZGHUHZUFZFHUGZKZVIVSWEWFEPQZUDUEZVHNOZUFZAHUGZKZGHUHZUFZFHUGZKZDEUIZDEUJOZEDUJOZKZXFXHXIXFVCVFKZVDKZXEKZWOKXHXFXMWOXFXLXEXFXKVDXFVCVFXFVAVBXFWPVAWPXEUKZWPVGVAVGWOUKZVGVEVAVEVFUKZVEVCVAVCVDUKZVCVAVAVAVBUKZVAULZUMZUMZUMZUMZUMZXFWPVBXNWPVGVBXOVGVEVBXPVEVCVBXQVAVBUNZUMZUMZUMZUMZUOZXFWPVFXNWPVGVFXOVEVFUNZUMZUMZUOXFWPVDXNWPVGVDXOVGVEVDXPVCVDUNZUMZUMZUMZUOWPXEUNZUOXFWPWOXNVGWOUNZUMZUOABCEDFGUPUMXFXFXIXFWPXEXFVGWOXFVEVFXFVCVDYJYQUOYMUOYTUOYRUOABCDEFGUPUMUOXFVDVFXGXJUQYQYMDEURUSUT $.
$}
