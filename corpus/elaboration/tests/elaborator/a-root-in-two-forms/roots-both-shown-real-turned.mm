$( tests/elaborator/a-root-in-two-forms/roots-both-shown-real-turned, elaborated from tests/elaborator/a-root-in-two-forms.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ tests/elaborator/a-root-in-two-forms/roots-one-shown-real.mm $]

${
  tests.elaborator.a-root-in-two-forms.roots-both-shown-real-turned $p |- ( ( ( ( A e. RR /\ B e. RR ) /\ 0 <_ A ) /\ 0 <_ B ) -> ( ( sqrt ` A ) = ( sqrt ` B ) <-> A = B ) ) $=
    ( cr wcel wa cc0 cle wbr csqrt cfv c2 cexp co wceq wb simpl id syl simpr jca resqrtth tests.elaborator.a-root-in-two-forms.roots-one-shown-real ) ACDZBCDZEZFAGHZEZFBGHZEZUEUHEZAIJZKLMZANZEUKBIJNABNOUIUJUMUIUEUHUIUCUDUIUGUCUGUHPZUGUEUCUEUFPZUEUCUCUCUDPZUCQZRZRZRZUIUGUDUNUGUEUDUOUCUDSRRTUGUHSTUIUCUFEUMUIUCUFUTUIUGUFUNUEUFSRTAUARTABUBR $.
$}
