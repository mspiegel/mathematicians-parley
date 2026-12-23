$( tests/elaborator/inequality-chains/inequality-chain, elaborated from tests/elaborator/inequality-chains.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.elaborator.inequality-chains.inequality-chain $p |- ( ( ( A e. RR /\ B e. RR ) /\ ( ( 0 < A /\ A <_ B ) /\ B < 1 ) ) -> ( 0 < B /\ B < 1 ) ) $=
    ( cr wcel wa cc0 clt wbr cle c1 cxr simpr simpl syl ltrelxr brel simpld simprd lerelxr xrltletrd jca ) ACDZBCDZEZFAGHZABIHZEZBJGHZEZEZFBGHUHUJFABUJFKDZAKDZUJUEUKULEZUJUGUEUJUIUGUDUILZUGUHMZNZUEUFMZNZFAKKGOPZNZQUJUKULUTRUJULBKDZUJUFULVAEUJUGUFUPUEUFLZNZABKKISPNRURVCTUJUGUHUNRUA $.
$}
