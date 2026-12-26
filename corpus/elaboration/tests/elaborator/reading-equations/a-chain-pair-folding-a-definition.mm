$( tests/elaborator/reading-equations/a-chain-pair-folding-a-definition, elaborated from tests/elaborator/reading-equations.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.elaborator.reading-equations.a-chain-pair-folding-a-definition $p |- ( ( ( A e. NN /\ B e. NN ) /\ ( ( 1 sigma A ) = B /\ B = ( 2 x. A ) ) ) -> ( A e. NN /\ ( 1 sigma A ) = ( 2 x. A ) ) ) $=
    ( cn wcel wa c1 csgm co wceq c2 cmul simpl id syl simpr simpld simprd eqtrd jca wb biid a1i mpbird ) ACDZBCDZEZFAGHZBIZBJAKHZIZEZEZUDUGUIIZEZUNULUDUMULUFUDUFUKLUFUDUDUDUELUDMNNULUGBUIULUHUJUFUKOZPULUHUJUOQRSUNUNTULUNUAUBUC $.
$}
