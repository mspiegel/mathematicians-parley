$( tests/elaborator/cases-on-several-lines-turned/an-order-turned, elaborated from tests/elaborator/cases-on-several-lines-turned.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/definitions.mm $]

${
  tests.elaborator.cases-on-several-lines-turned.an-order-turned $p |- ( ( ( ( A e. RR /\ B e. RR ) /\ ( A < 1 \/ 2 < A ) ) /\ ( B = 1 \/ B = 2 ) ) -> ( A + B ) <_ ( A + B ) ) $=
    ( cr wcel wa c1 clt wbr c2 wo wceq caddc co cle simpl id syl simpr readdcld leidd adantr jca mpjaodan ) ACDZBCDZEZAFGHZIAGHZJZEZBFKZBIKZJZEZUGABLMZUONHZUHUNUGEZUKUPULUQUKEZUOURABURUQUDUQUKOZUQUNUDUNUGOZUNUJUDUJUMOZUJUFUDUFUIOZUFUDUDUDUEOZUDPZQZQZQZQZQURUQUEUSUQUNUEUTUNUJUEVAUJUFUEVBUDUERZQZQZQZQSTUQULEZVMUPVMUQULUQUQULUQUNUGUNUNUGUNPUAUNUGRUBUAUQULRUBVMUOVMABVMUQUDUQULOZVHQVMUQUEVNVLQSTQUNUMUGUJUMRZUAUCUNUHEZUKUPULVPUKEZUOVQABVQVPUDVPUKOZVPUNUDUNUHOZVGQZQVQVPUEVRVPUNUEVSVKQZQSTVPULEZUOWBABWBVPUDVPULOZVTQWBVPUEWCWAQSTUNUMUHVOUAUCUNUJUIVAUFUIRQUC $.
$}
