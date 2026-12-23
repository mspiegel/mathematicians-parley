$( proofs/hammack/scaled-gcd-bound/gcd-positive, elaborated from proofs/hammack/scaled-gcd-bound.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  proofs.hammack.scaled-gcd-bound.gcd-positive $p |- ( ( ( A e. ZZ /\ B e. ZZ ) /\ -. ( A = 0 /\ B = 0 ) ) -> ( A gcd B ) e. NN ) $=
    ( cz wcel wa cc0 wceq wn cgcd co cn0 wne cn simpl id syl simpr gcdcl syl2anc cdvds wbr jca gcddvds simpld breq1d mpbid wb 0dvds simprd pm2.21dd ex pm2.01d df-ne a1i mpbird elnnne0 sylibr ) ACDZBCDZEZAFGZBFGZEZHZEZABIJZKDZVFFLZEVFMDVEVGVHVEURUSVGVEUTURUTVDNZUTURURURUSNZUROZPZPZVEUTUSVIURUSQZPZABRSVEVHVFFGZHZVEVPVEVPVQVEVPEZVCVQVRVAVBVRFATUAZVAVRVFATUAZVSVRVEVTVEVPNZVEVTVFBTUAZVEUTVTWBEZVEURUSVMVOUBZABUCZPZUDPVRVFFATVEVPQZUEUFVRURVSVAUGVRVEURWAVMPAUHPUFVRFBTUAZVBVRWBWHVRVEWBWAVEVTWBWFUIPVRVFFBTWGUEUFVRUSWHVBUGVRVEUSWAVOPBUHPUFUBVRVEVDWAUTVDQPUJUKULVHVQUGVEVFFUMUNUOUBVFUPUQ $.
$}
