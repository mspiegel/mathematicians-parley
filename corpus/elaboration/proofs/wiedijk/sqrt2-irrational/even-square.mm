$( proofs/wiedijk/sqrt2-irrational/even-square, elaborated from proofs/wiedijk/sqrt2-irrational.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/proved.mm $]
$[ proofs/wiedijk/sqrt2-irrational/odd-square.mm $]

${
  $d A k $.
  proofs.wiedijk.sqrt2-irrational.even-square $p |- ( ( A e. ZZ /\ E. k e. ZZ ( A ^ 2 ) = ( 2 x. k ) ) -> E. k e. ZZ A = ( 2 x. k ) ) $=
    ( cz wcel c2 cexp co cv cmul wceq wrex wa cdvds wbr wn wo simpl id syl gevenodd wi simpr jca proofs.wiedijk.sqrt2-irrational.odd-square gnotboth pm2.21dd ex pm2.01d orel2 mpd ) ACDZAEFGZEBHZIGZJZBCKZLZAUNJZBCKZUKEAMNZOZLZPZUSUQUKVCUQUKUKUKUPQUKRSBATSUQVBOZVCUSUAUQVBUQVBVDUQVBLZULCDZEULMNZOZLZVDVEUKVBLVIVEUKVBVEVBUKUQVBUBZUKVAQSVJUCAUDSVEUPVIOVEUQUPUQVBQUKUPUBSBULUESUFUGUHVBUSUISUJ $.
$}
