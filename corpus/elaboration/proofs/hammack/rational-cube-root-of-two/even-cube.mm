$( proofs/hammack/rational-cube-root-of-two/even-cube, elaborated from proofs/hammack/rational-cube-root-of-two.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/proved.mm $]
$[ proofs/hammack/rational-cube-root-of-two/odd-cube.mm $]

${
  $d A k $.
  proofs.hammack.rational-cube-root-of-two.even-cube $p |- ( ( A e. ZZ /\ E. k e. ZZ ( A ^ 3 ) = ( 2 x. k ) ) -> E. k e. ZZ A = ( 2 x. k ) ) $=
    ( cz wcel c3 cexp co c2 cv cmul wceq wrex wa cdvds wbr wn wo simpl id syl gevenodd wi simpr jca proofs.hammack.rational-cube-root-of-two.odd-cube gnotboth pm2.21dd ex pm2.01d orel2 mpd ) ACDZAEFGZHBIZJGZKZBCLZMZAUOKZBCLZULHANOZPZMZQZUTURULVDURULULULUQRULSTBAUATURVCPZVDUTUBURVCURVCVEURVCMZUMCDZHUMNOZPZMZVEVFULVCMVJVFULVCVFVCULURVCUCZULVBRTVKUDAUETVFUQVJPVFURUQURVCRULUQUCTBUMUFTUGUHUIVCUTUJTUK $.
$}
