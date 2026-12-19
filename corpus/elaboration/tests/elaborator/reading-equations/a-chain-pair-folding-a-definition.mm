$( tests/elaborator/reading-equations/a-chain-pair-folding-a-definition, elaborated from tests/elaborator/reading-equations.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/definitions.mm $]

${
  tests.elaborator.reading-equations.a-chain-pair-folding-a-definition $p |- ( ( ( A e. NN /\ B e. NN ) /\ ( ( 1 sigma A ) = B /\ B = ( 2 x. A ) ) ) -> ( A e. NN /\ ( 1 sigma A ) = ( 2 x. A ) ) ) $=
    ( cn wcel wa c1 csgm co wceq c2 cmul simpl id syl simpr simpld simprd eqtrd jca wb biid a1i mpbird ) ACDZBCDZEZFAGHZBIZBJAKHZIZEZEZUDUGUIIZEZUNULUDUMULUFUDUFUKLUFUDUDUDUELUDMNNULUGBUIULUHUJUFUKOZPULUHUJUOQRSUNUNTULUNUAUBUC $.
$}
