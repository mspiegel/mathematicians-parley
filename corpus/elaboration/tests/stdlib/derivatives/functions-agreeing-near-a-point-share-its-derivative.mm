$( tests/stdlib/derivatives/functions-agreeing-near-a-point-share-its-derivative, elaborated from tests/stdlib/derivatives.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/derivatives/derivative-local.mm $]

${
  $d j k m x $.
  $d A j k m x $.
  $d B j k m x $.
  $d C j k m x $.
  $d D j k m x $.
  $d E j k m x $.
  $d F j k m x $.
  $d G j k m x $.
  tests.stdlib.derivatives.functions-agreeing-near-a-point-share-its-derivative $p |- ( ( ( ( ( ( ( ( ( ( ( A e. ~P RR /\ B e. ~P RR ) /\ C : A --> RR ) /\ D : B --> RR ) /\ E e. RR ) /\ F e. RR ) /\ G e. RR ) /\ 0 < G ) /\ ( ( E - G ) (,) ( E + G ) ) C_ ( A i^i B ) ) /\ A. j e. ( ( E - G ) (,) ( E + G ) ) ( C ` j ) = ( D ` j ) ) /\ A. k e. RR ( 0 < k -> E. m e. RR ( ( 0 < m /\ ( ( E - m ) (,) ( E + m ) ) C_ dom C ) /\ A. x e. RR ( ( 0 < ( abs ` ( x - E ) ) /\ ( abs ` ( x - E ) ) < m ) -> ( abs ` ( ( ( ( C ` x ) - ( C ` E ) ) / ( x - E ) ) - F ) ) < k ) ) ) ) -> A. k e. RR ( 0 < k -> E. m e. RR ( ( 0 < m /\ ( ( E - m ) (,) ( E + m ) ) C_ dom D ) /\ A. x e. RR ( ( 0 < ( abs ` ( x - E ) ) /\ ( abs ` ( x - E ) ) < m ) -> ( abs ` ( ( ( ( D ` x ) - ( D ` E ) ) / ( x - E ) ) - F ) ) < k ) ) ) ) $=
    ( cr cpw wcel wa wf cc0 clt wbr cmin co caddc cioo cin wss cv cfv wceq wral cdm cabs cdiv wi wrex simpl id syl simpr jca stdlib.derivatives.derivative-local ) BLMZNZCVANZOZBLDPZOZCLEPZOZILNZOZJLNZOZKLNZOZQKRSZOZIKTUAZIKUBUAZUCUAZBCUDZUEZOZFUFZDUGZWCEUGZUHZFVSUIZOZQGUFZRSZQHUFZRSZIWKTUAZIWKUBUAZUCUAZDUJZUEZOZQAUFZITUAZUKUGZRSZXAWKRSZOZWSDUGZIDUGZTUAZWTULUAZJTUAZUKUGZWIRSZUMZALUIZOZHLUNZUMZGLUIZOZXRWJWLWOEUJUEOXDWSEUGIEUGTUAWTULUAJTUAUKUGWIRSUMALUIOHLUNUMGLUIXRWHXQXRWBWGXRVPWAXRVNVOXRVLVMXRVJVKXRVHVIXRVFVGXRVDVEXRVBVCXRWHVBWHXQUOZWHWBVBWBWGUOZWBVPVBVPWAUOZVPVNVBVNVOUOZVNVLVBVLVMUOZVLVJVBVJVKUOZVJVHVBVHVIUOZVHVFVBVFVGUOZVFVDVBVDVEUOZVDVBVBVBVCUOVBUPUQUQUQUQUQUQUQUQUQUQXRWHVCXSWHWBVCXTWBVPVCYAVPVNVCYBVNVLVCYCVLVJVCYDVJVHVCYEVHVFVCYFVFVDVCYGVBVCURUQUQUQUQUQUQUQUQUQUSXRWHVEXSWHWBVEXTWBVPVEYAVPVNVEYBVNVLVEYCVLVJVEYDVJVHVEYEVHVFVEYFVDVEURUQUQUQUQUQUQUQUQUSXRWHVGXSWHWBVGXTWBVPVGYAVPVNVGYBVNVLVGYCVLVJVGYDVJVHVGYEVFVGURUQUQUQUQUQUQUQUSXRWHVIXSWHWBVIXTWBVPVIYAVPVNVIYBVNVLVIYCVLVJVIYDVHVIURUQUQUQUQUQUQUSXRWHVKXSWHWBVKXTWBVPVKYAVPVNVKYBVNVLVKYCVJVKURUQUQUQUQUQUSXRWHVMXSWHWBVMXTWBVPVMYAVPVNVMYBVLVMURUQUQUQUQUSXRWHVOXSWHWBVOXTWBVPVOYAVNVOURUQUQUQUSXRWHWAXSWHWBWAXTVPWAURUQUQUSXRWHWGXSWBWGURUQUSWHXQURUSABCDEFGHIJKUTUQ $.
$}
