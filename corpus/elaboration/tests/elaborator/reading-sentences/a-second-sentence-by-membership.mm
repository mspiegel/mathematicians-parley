$( tests/elaborator/reading-sentences/a-second-sentence-by-membership, elaborated from tests/elaborator/reading-sentences.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.elaborator.reading-sentences.a-second-sentence-by-membership $p |- ( ( ( ( A e. RR /\ B e. RR ) /\ 0 <_ B ) /\ ( A = 1 /\ ( sqrt ` B ) e. RR ) ) -> ( ( sqrt ` B ) + 1 ) e. RR ) $=
    ( cr wcel wa cc0 cle wbr c1 wceq csqrt cfv caddc co simpl simpr syl 1re a1i readdcld jca simprd ) ACDZBCDZEZFBGHZEZAIJZBKLZCDZEZEZUFUIIMNZCDZULUFUNULUGUFUGUKOUEUFPQULUIIULUKUJUGUKPUHUJPQICDULRSTUAUB $.
$}
