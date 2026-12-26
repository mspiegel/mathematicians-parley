$( tests/stdlib/sequences/a-sequence-near-its-limit, elaborated from tests/stdlib/sequences.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/sequences/limit-by-a-bound.mm $]

${
  $d j k m n q r $.
  $d A j k m n q r $.
  $d B j k m n q r $.
  tests.stdlib.sequences.a-sequence-near-its-limit $p |- ( ( ( ( A : NN --> RR /\ B : NN --> RR ) /\ A. j e. NN ( abs ` ( ( A ` j ) - 4 ) ) <_ ( B ` j ) ) /\ A. k e. RR ( 0 < k -> E. m e. NN A. n e. NN ( m <_ n -> ( abs ` ( ( B ` n ) - 0 ) ) < k ) ) ) -> A. k e. RR ( 0 < k -> E. m e. NN A. n e. NN ( m <_ n -> ( abs ` ( ( A ` n ) - 4 ) ) < k ) ) ) $=
    ( cn cr wf wa cv cfv c4 cmin co cabs cle wbr wral cc0 clt wi wrex wcel vq simpl id syl simpr jca 4re a1i wb vr wceq fveq2d oveq1d breq12d cbvralvw bitr4i mpbid stdlib.sequences.limit-by-a-bound ) GHAIZGHBIZJZCKZALZMNOZPLZVFBLZQRZCGSZJZTDKZUARZEKZFKZQRZVQBLZTNOZPLZVNUARZUBZFGSZEGUCZUBZDHSZJZVEMHUDZJZUEKZALZMNOZPLZWKBLZQRZUEGSZJZWGJVOVRVQALMNOPLVNUARUBFGSEGUCUBDHSWHWRWGWHWJWQWHVEWIWHVCVDWHVMVCVMWGUFZVMVEVCVEVLUFZVEVCVCVCVDUFVCUGUHUHUHWHVMVDWSVMVEVDWTVCVDUIUHUHUJWIWHUKULUJWHVLWQWHVMVLWSVEVLUIUHVLWQUMWHVLUNKZALZMNOZPLZXABLZQRZUNGSWQVKXFCUNGVFXAUOZVIXDVJXEQXGVHXCPXGVGXBMNXGVFXAAXGUGZUPUQUPXGVFXABXHUPURUSWPXFUEUNGWKXAUOZWNXDWOXEQXIWMXCPXIWLXBMNXIWKXAAXIUGZUPUQUPXIWKXABXJUPURUSUTULVAUJVMWGUIUJABMUEDEFVBUH $.
$}
