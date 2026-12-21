$( tests/elaborator/inequality-chains/inequality-chain, elaborated from tests/elaborator/inequality-chains.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/definitions.mm $]

${
  tests.elaborator.inequality-chains.inequality-chain $p |- ( ( ( A e. RR /\ B e. RR ) /\ ( ( 0 < A /\ A <_ B ) /\ B < 1 ) ) -> ( 0 < B /\ B < 1 ) ) $=
    ( cr wcel wa cc0 clt wbr cle c1 cxr simpr simpl syl ltrelxr brel simpld simprd lerelxr xrltletrd jca ) ACDZBCDZEZFAGHZABIHZEZBJGHZEZEZFBGHUHUJFABUJFKDZAKDZUJUEUKULEZUJUGUEUJUIUGUDUILZUGUHMZNZUEUFMZNZFAKKGOPZNZQUJUKULUTRUJULBKDZUJUFULVAEUJUGUFUPUEUFLZNZABKKISPNRURVCTUJUGUHUNRUA $.
$}
