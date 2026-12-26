$( proofs/hammack/limit-unique/limit-unique, elaborated from proofs/hammack/limit-unique.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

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
