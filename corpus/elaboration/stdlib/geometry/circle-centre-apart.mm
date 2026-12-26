$( stdlib/geometry/circle-centre-apart, elaborated from corpus/stdlib/geometry.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/proved.mm $]

${
  stdlib.geometry.circle-centre-apart $p |- ( ( ( ( ( A e. CC /\ B e. CC ) /\ C e. CC ) /\ -. A = B ) /\ ( abs ` ( A - C ) ) = ( abs ` ( B - C ) ) ) -> -. A = C ) $=
    ( cc wcel wa wceq wn cmin co cabs cfv simpr cc0 wb simpl syl wi id gdist0 mpd mpbird eqeq1d mpbid eqcomd eqtrd pm2.21dd ex pm2.01d ) ADEZBDEZFZCDEZFZABGZHZFZACIJZKLZBCIJZKLZGZFZACGZVCVDVDHZVCVDFZUOVEVFACBVCVDMZVFBCVFVANGZBCGZVFUSNGZVHVFVJVDVGVFUMVJVDOZVFVCUMVCVDPZVCUQUMUQVBPZUQUNUMUNUPPZULUMMZQZQZQZVFUJUMVKRVFVCUJVLVCUQUJVMUQUNUJVNUNULUJULUMPZULUJUJUJUKPUJSQQQQQACTQUAUBVFUSVANVFVCVBVLUQVBMQUCUDVFUMVHVIOZVRVFUKUMVTRVFVCUKVLVCUQUKVMUQUNUKVNUNULUKVSUJUKMQQQQBCTQUAUDUEUFVFVCUPVLVCUQUPVMUNUPMQQUGUHUI $.
$}
