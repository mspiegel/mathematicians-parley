$( tests/stdlib/derivatives/a-difference-has-the-difference-of-derivatives, elaborated from tests/stdlib/derivatives.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/derivatives/derivative-difference.mm $]

${
  $d k m x $.
  $d A k m x $.
  $d B k m x $.
  $d C k m x $.
  $d D k m x $.
  $d E k m x $.
  $d F k m x $.
  $d G k m x $.
  tests.stdlib.derivatives.a-difference-has-the-difference-of-derivatives $p |- ( ( ( ( ( ( ( ( ( A e. ~P RR /\ B e. ~P RR ) /\ C : A --> RR ) /\ D : B --> RR ) /\ E e. RR ) /\ F e. RR ) /\ G e. RR ) /\ A. k e. RR ( 0 < k -> E. m e. RR ( ( 0 < m /\ ( ( E - m ) (,) ( E + m ) ) C_ dom C ) /\ A. x e. RR ( ( 0 < ( abs ` ( x - E ) ) /\ ( abs ` ( x - E ) ) < m ) -> ( abs ` ( ( ( ( C ` x ) - ( C ` E ) ) / ( x - E ) ) - F ) ) < k ) ) ) ) /\ A. k e. RR ( 0 < k -> E. m e. RR ( ( 0 < m /\ ( ( E - m ) (,) ( E + m ) ) C_ dom D ) /\ A. x e. RR ( ( 0 < ( abs ` ( x - E ) ) /\ ( abs ` ( x - E ) ) < m ) -> ( abs ` ( ( ( ( D ` x ) - ( D ` E ) ) / ( x - E ) ) - G ) ) < k ) ) ) ) -> A. k e. RR ( 0 < k -> E. m e. RR ( ( 0 < m /\ ( ( E - m ) (,) ( E + m ) ) C_ dom ( C oF - D ) ) /\ A. x e. RR ( ( 0 < ( abs ` ( x - E ) ) /\ ( abs ` ( x - E ) ) < m ) -> ( abs ` ( ( ( ( ( C oF - D ) ` x ) - ( ( C oF - D ) ` E ) ) / ( x - E ) ) - ( F - G ) ) ) < k ) ) ) ) $=
    ( cr cpw wcel wa wf cc0 cv clt wbr cmin co caddc cioo cdm wss cabs cfv cdiv wi wral wrex cof simpl id syl simpr jca stdlib.derivatives.derivative-difference ) BKLZMZCUSMZNZBKDOZNZCKEOZNZHKMZNZIKMZNZJKMZNZPFQZRSZPGQZRSZHVOTUAZHVOUBUAZUCUAZDUDZUEZNZPAQZHTUAZUFUGZRSZWEVORSZNZWCDUGZHDUGZTUAZWDUHUAZITUAZUFUGZVMRSZUIZAKUJZNZGKUKZUIZFKUJZNZVNVPVSEUDZUEZNZWHWCEUGZHEUGZTUAZWDUHUAZJTUAZUFUGZVMRSZUIZAKUJZNZGKUKZUIZFKUJZNZXSVNVPVSDETULZUAZUDUENWHWCYAUGHYAUGTUAWDUHUAIJTUATUAUFUGVMRSUIAKUJNGKUKUIFKUJXSXBXRXSVLXAXSVJVKXSVHVIXSVFVGXSVDVEXSVBVCXSUTVAXSXBUTXBXRUMZXBVLUTVLXAUMZVLVJUTVJVKUMZVJVHUTVHVIUMZVHVFUTVFVGUMZVFVDUTVDVEUMZVDVBUTVBVCUMZVBUTUTUTVAUMUTUNUOUOUOUOUOUOUOUOXSXBVAYBXBVLVAYCVLVJVAYDVJVHVAYEVHVFVAYFVFVDVAYGVDVBVAYHUTVAUPUOUOUOUOUOUOUOUQXSXBVCYBXBVLVCYCVLVJVCYDVJVHVCYEVHVFVCYFVFVDVCYGVBVCUPUOUOUOUOUOUOUQXSXBVEYBXBVLVEYCVLVJVEYDVJVHVEYEVHVFVEYFVDVEUPUOUOUOUOUOUQXSXBVGYBXBVLVGYCVLVJVGYDVJVHVGYEVFVGUPUOUOUOUOUQXSXBVIYBXBVLVIYCVLVJVIYDVHVIUPUOUOUOUQXSXBVKYBXBVLVKYCVJVKUPUOUOUQXSXBXAYBVLXAUPUOUQXBXRUPUQABCDEFGHIJURUO $.
$}
