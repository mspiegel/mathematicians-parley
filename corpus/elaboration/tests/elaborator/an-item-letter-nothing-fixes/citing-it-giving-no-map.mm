$( tests/elaborator/an-item-letter-nothing-fixes/citing-it-giving-no-map, elaborated from tests/elaborator/an-item-letter-nothing-fixes.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ tests/elaborator/an-item-letter-nothing-fixes/a-lemma-with-an-unused-map.mm $]

${
  $d A t $.
  $d B t $.
  $d C t $.
  $d D t $.
  $d E t $.
  tests.elaborator.an-item-letter-nothing-fixes.citing-it-giving-no-map $p |- ( ( ( ( ( A e. _V /\ B e. _V ) /\ C : A --> B ) /\ D e. ~P A ) /\ E e. ~P A ) -> A. t e. D t e. ( D u. E ) ) $=
    ( cvv wcel wa wf cpw cv cun wral simpl id syl simpr jca tests.elaborator.an-item-letter-nothing-fixes.a-lemma-with-an-unused-map ) BGHZCGHZIZBCDJZIZEBKZHZIZFUFHZIZUJALEFMHAENUJUHUIUJUEUGUJUCUDUJUAUBUJUHUAUHUIOZUHUEUAUEUGOZUEUCUAUCUDOZUCUAUAUAUBOUAPQQQQUJUHUBUKUHUEUBULUEUCUBUMUAUBRQQQSUJUHUDUKUHUEUDULUCUDRQQSUJUHUGUKUEUGRQSUHUIRSABCDEFTQ $.
$}
