$( stdlib/functions/number-times-function-type, elaborated from corpus/stdlib/functions.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/proved.mm $]

${
  $d k m x $.
  $d A k m x $.
  $d B k m x $.
  $d C k m x $.
  stdlib.functions.number-times-function-type $p |- ( ( ( A e. ~P RR /\ B : A --> RR ) /\ C e. RR ) -> ( ( dom B X. { C } ) oF x. B ) : A --> RR ) $=
    ( cr cpw wcel wf wa cdm csn cxp cmul cof co wfn vx cv cfv wral cvv w3a simpl id syl elex simpr 3jca gofcfn1 vm wceq jca gofcval1 ffvelcdm syl2anc remulcld eqeltrd ralrimiva wb vk fveq2d eleq1d cbvralvw bitr4i a1i mpbid ffnfv sylibr ) ADEZFZADBGZHZCDFZHZBIZCJZKZBLMZNZAOZPQZVRRZDFZPASZHADVRGVMVSWCVMATFZVJVLUAVSVMWDVJVLVMVIWDVMVKVIVKVLUBZVKVIVIVIVJUBZVIUCZUDZUDZAVHUEZUDZVMVKVJWEVIVJUFZUDZVKVLUFZUGACLBTUHUDVMUIQZVRRZDFZUIASZWCVMWQUIAVMWOAFZHZWPCWOBRZLNZDWTWDVJHZVLWSHZHWPXBUJWTXCXDWTWDVJWTVMWDVMWSUBZWKUDWTVMVJXEWMUDZUKWTVLWSWTVMVLXEWNUDZVMWSUFZUKUKAWOCLBTULUDWTCXAXGWTVJWSXADFXFXHADWOBUMUNUOUPUQWRWCURVMWRUSQZVRRZDFZUSASWCWQXKUIUSAWOXIUJZWPXJDXLWOXIVRXLUCUTVAVBWBXKPUSAVTXIUJZWAXJDXMVTXIVRXMUCUTVAVBVCVDVEUKPADVRVFVG $.
$}
