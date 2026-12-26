$( proofs/hammack/ln-is-injective/ln-is-injective, elaborated from proofs/hammack/ln-is-injective.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  proofs.hammack.ln-is-injective.ln-is-injective $p |- ( ( ( ( ( A e. RR /\ B e. RR ) /\ 0 < A ) /\ 0 < B ) /\ ( log ` A ) = ( log ` B ) ) -> A = B ) $=
    ( cr wcel wa cc0 clt wbr clog cfv wceq ce crp simpl id syl simpr jca wb elrp a1i mpbird reeflog eqcomd fveq2d eqtrd ) ACDZBCDZEZFAGHZEZFBGHZEZAIJZBIJZKZEZAUOLJZBUQAUNLJZURUQUSAUQAMDZUSAKUQUTUGUJEZUQUGUJUQUMUGUMUPNZUMUKUGUKULNZUKUIUGUIUJNZUIUGUGUGUHNUGOPPPPUQUMUJVBUMUKUJVCUIUJQPPRUTVASUQATUAUBAUCPUDUQUNUOLUMUPQUEUFUQBMDZURBKUQVEUHULEZUQUHULUQUMUHVBUMUKUHVCUKUIUHVDUGUHQPPPUQUMULVBUKULQPRVEVFSUQBTUAUBBUCPUF $.
$}
