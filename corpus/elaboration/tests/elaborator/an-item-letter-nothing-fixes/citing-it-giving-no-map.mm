$( tests/elaborator/an-item-letter-nothing-fixes/citing-it-giving-no-map, elaborated from tests/elaborator/an-item-letter-nothing-fixes.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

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
