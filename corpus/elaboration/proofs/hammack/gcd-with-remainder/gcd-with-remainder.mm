$( proofs/hammack/gcd-with-remainder/gcd-with-remainder, elaborated from proofs/hammack/gcd-with-remainder.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/proved.mm $]

${
  proofs.hammack.gcd-with-remainder.gcd-with-remainder $p |- ( ( ( ( ( A e. ZZ /\ B e. NN ) /\ C e. ZZ ) /\ D e. ZZ ) /\ A = ( ( C x. B ) + D ) ) -> ( A gcd B ) = ( D gcd B ) ) $=
    ( cz wcel cn wa cmul co caddc wceq cgcd cmo simpl id syl simpr jca modgcd eqcomd oveq1d w3a 3jca gmuladdmod eqtrd ) AEFZBGFZHZCEFZHZDEFZHZACBIJZDKJZLZHZABMJZDBNJZBMJZDBMJZUQURABNJZBMJZUTUQVCURUQUIVCURLUQUGUHUQUMUGUMUPOZUMUKUGUKULOZUKUIUGUIUJOZUIUGUGUGUHOUGPQQQQUQUMUHVDUMUKUHVEUKUIUHVFUGUHRZQZQZQZSABTQUAUQVBUSBMUQVBUOBNJZUSUQAUOBNUMUPRUBUQULUHUJUCVKUSLUQULUHUJUQUMULVDUKULRZQZVJUQUMUJVDUMUKUJVEUIUJRQQUDDBCUEQUFUBUFUQULUHHUTVALUQULUHVMVJSDBTQUF $.
$}
