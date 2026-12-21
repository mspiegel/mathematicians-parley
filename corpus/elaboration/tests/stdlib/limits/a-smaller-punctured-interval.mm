$( tests/stdlib/limits/a-smaller-punctured-interval, elaborated from tests/stdlib/limits.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/limits/punctured-interval-shrinks.mm $]

${
  tests.stdlib.limits.a-smaller-punctured-interval $p |- ( ( ( ( A e. ~P RR /\ B e. RR ) /\ C e. RR ) /\ ( ( ( B - 1 ) (,) ( B + 1 ) ) \ { B } ) C_ A ) -> ( ( ( B - if ( 1 <_ C , 1 , C ) ) (,) ( B + if ( 1 <_ C , 1 , C ) ) ) \ { B } ) C_ A ) $=
    ( cr cpw wcel wa c1 cmin co caddc cioo csn cdif wss cle wbr cif simpl id syl simpr jca 1re a1i stdlib.limits.punctured-interval-shrinks ) ADEZFZBDFZGZCDFZGZBHIJZBHKJZLJZBMZNZAOZGZUJHDFZGZUKGZURGBHCPQZHCRZIJBVDKJLJUPNAOUSVBURUSVAUKUSUJUTUSUHUIUSULUHULURSZULUJUHUJUKSZUJUHUHUHUISUHTUAUAUAUSULUIVEULUJUIVFUHUIUBUAUAUCUTUSUDUEUCUSULUKVEUJUKUBUAUCULURUBUCABHCUFUA $.
$}
