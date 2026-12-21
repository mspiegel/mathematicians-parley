$( stdlib/functions/function-minus-number-type, elaborated from corpus/stdlib/functions.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/proved.mm $]

${
  $d k m x $.
  $d A k m x $.
  $d B k m x $.
  $d C k m x $.
  stdlib.functions.function-minus-number-type $p |- ( ( ( A e. ~P RR /\ B : A --> RR ) /\ C e. RR ) -> ( B oF - ( dom B X. { C } ) ) : A --> RR ) $=
    ( cr cpw wcel wf wa cdm csn cxp cmin cof co wfn vx cv cfv wral cvv w3a simpl id syl elex simpr 3jca gofcfn2 vm wceq jca gofcval2 ffvelcdm syl2anc resubcld eqeltrd ralrimiva wb vk fveq2d eleq1d cbvralvw bitri a1i mpbid ffnfv sylibr ) ADEZFZADBGZHZCDFZHZBBIZCJZKZLMZNZAOZPQZVRRZDFZPASZHADVRGVMVSWCVMATFZVJVLUAVSVMWDVJVLVMVIWDVMVKVIVKVLUBZVKVIVIVIVJUBZVIUCZUDZUDZAVHUEZUDZVMVKVJWEVIVJUFZUDZVKVLUFZUGACLBTUHUDVMUIQZVRRZDFZUIASZWCVMWQUIAVMWOAFZHZWPWOBRZCLNZDWTWDVJHZVLWSHZHWPXBUJWTXCXDWTWDVJWTVMWDVMWSUBZWKUDWTVMVJXEWMUDZUKWTVLWSWTVMVLXEWNUDZVMWSUFZUKUKAWOCLBTULUDWTXACWTVJWSXADFXFXHADWOBUMUNXGUOUPUQWRWCURVMWRUSQZVRRZDFZUSASWCWQXKUIUSAWOXIUJZWPXJDXLWOXIVRXLUCUTVAVBXKWBUSPAXIVTUJZXJWADXMXIVTVRXMUCUTVAVBVCVDVEUKPADVRVFVG $.
$}
