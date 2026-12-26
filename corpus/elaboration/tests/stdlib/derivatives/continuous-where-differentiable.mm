$( tests/stdlib/derivatives/continuous-where-differentiable, elaborated from tests/stdlib/derivatives.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/derivatives/differentiable-on-continuous.mm $]

${
  $d c j k m x $.
  $d A c j k m x $.
  $d B c j k m x $.
  tests.stdlib.derivatives.continuous-where-differentiable $p |- ( ( ( A e. ~P RR /\ B : A --> RR ) /\ A. c e. A E. j e. RR A. k e. RR ( 0 < k -> E. m e. RR ( ( 0 < m /\ ( ( c - m ) (,) ( c + m ) ) C_ dom B ) /\ A. x e. RR ( ( 0 < ( abs ` ( x - c ) ) /\ ( abs ` ( x - c ) ) < m ) -> ( abs ` ( ( ( ( B ` x ) - ( B ` c ) ) / ( x - c ) ) - j ) ) < k ) ) ) ) -> ( A C_ dom B /\ A. c e. A A. k e. RR ( 0 < k -> E. m e. RR ( 0 < m /\ A. x e. A ( ( abs ` ( x - c ) ) < m -> ( abs ` ( ( B ` x ) - ( B ` c ) ) ) < k ) ) ) ) ) $=
    ( cr cpw wcel wf wa cc0 cv clt wbr cmin co caddc cioo cdm wss cabs cfv cdiv wi wral wrex simpl id syl simpr jca stdlib.derivatives.differentiable-on-continuous ) BHIZJZBHCKZLZMENZOPZMFNZOPZGNZVAQRZVCVASRZTRZCUAZUBZLZMANZVCQRZUCUDZOPZVLVAOPZLZVJCUDZVCCUDZQRZVKUERZDNZQRZUCUDZUSOPZUFZAHUGZLZFHUHZUFZEHUGZDHUHZGBUGZLZWLBVGUBUTVBVNVRUCUDUSOPUFABUGLFHUHUFEHUGGBUGLWLURWKWLUPUQWLURUPURWKUIZURUPUPUPUQUIUPUJUKUKWLURUQWMUPUQULUKUMURWKULUMABCDEFGUNUK $.
$}
