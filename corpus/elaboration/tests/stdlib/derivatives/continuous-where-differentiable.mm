$( tests/stdlib/derivatives/continuous-where-differentiable, elaborated from tests/stdlib/derivatives.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/derivatives/differentiable-on-continuous.mm $]

${
  $d c j k m x $.
  $d A c j k m x $.
  $d B c j k m x $.
  tests.stdlib.derivatives.continuous-where-differentiable $p |- ( ( ( A e. ~P RR /\ B : A --> RR ) /\ A. c e. A E. j e. RR A. k e. RR ( 0 < k -> E. m e. RR ( ( 0 < m /\ ( ( c - m ) (,) ( c + m ) ) C_ dom B ) /\ A. x e. RR ( ( 0 < ( abs ` ( x - c ) ) /\ ( abs ` ( x - c ) ) < m ) -> ( abs ` ( ( ( ( B ` x ) - ( B ` c ) ) / ( x - c ) ) - j ) ) < k ) ) ) ) -> ( A C_ dom B /\ A. c e. A A. k e. RR ( 0 < k -> E. m e. RR ( 0 < m /\ A. x e. A ( ( abs ` ( x - c ) ) < m -> ( abs ` ( ( B ` x ) - ( B ` c ) ) ) < k ) ) ) ) ) $=
    ( cr cpw wcel wf wa cc0 cv clt wbr cmin co caddc cioo cdm wss cabs cfv cdiv wi wral wrex simpl id syl simpr jca stdlib.derivatives.differentiable-on-continuous ) BHIZJZBHCKZLZMENZOPZMFNZOPZGNZVAQRZVCVASRZTRZCUAZUBZLZMANZVCQRZUCUDZOPZVLVAOPZLZVJCUDZVCCUDZQRZVKUERZDNZQRZUCUDZUSOPZUFZAHUGZLZFHUHZUFZEHUGZDHUHZGBUGZLZWLBVGUBUTVBVNVRUCUDUSOPUFABUGLFHUHUFEHUGGBUGLWLURWKWLUPUQWLURUPURWKUIZURUPUPUPUQUIUPUJUKUKWLURUQWMUPUQULUKUMURWKULUMABCDEFGUNUK $.
$}
