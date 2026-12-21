$( tests/stdlib/derivatives/functions-agreeing-near-a-point-share-its-derivative, elaborated from tests/stdlib/derivatives.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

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
