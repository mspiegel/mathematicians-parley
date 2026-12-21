$( tests/stdlib/limits/a-limit-of-a-difference, elaborated from tests/stdlib/limits.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/proved.mm $]
$[ stdlib/limits/limit-difference.mm $]

${
  $d k m x $.
  $d A k m x $.
  $d B k m x $.
  $d C k m x $.
  $d D k m x $.
  $d E k m x $.
  tests.stdlib.limits.a-limit-of-a-difference $p |- ( ( ( ( ( ( ( A : RR --> RR /\ B : RR --> RR ) /\ C e. RR ) /\ D e. RR ) /\ E e. RR ) /\ A. k e. RR ( 0 < k -> E. m e. RR ( ( 0 < m /\ ( ( ( C - m ) (,) ( C + m ) ) \ { C } ) C_ dom A ) /\ A. x e. RR ( ( 0 < ( abs ` ( x - C ) ) /\ ( abs ` ( x - C ) ) < m ) -> ( abs ` ( ( A ` x ) - D ) ) < k ) ) ) ) /\ A. k e. RR ( 0 < k -> E. m e. RR ( ( 0 < m /\ ( ( ( C - m ) (,) ( C + m ) ) \ { C } ) C_ dom B ) /\ A. x e. RR ( ( 0 < ( abs ` ( x - C ) ) /\ ( abs ` ( x - C ) ) < m ) -> ( abs ` ( ( B ` x ) - E ) ) < k ) ) ) ) -> A. k e. RR ( 0 < k -> E. m e. RR ( ( 0 < m /\ ( ( ( C - m ) (,) ( C + m ) ) \ { C } ) C_ dom ( A oF - B ) ) /\ A. x e. RR ( ( 0 < ( abs ` ( x - C ) ) /\ ( abs ` ( x - C ) ) < m ) -> ( abs ` ( ( ( A oF - B ) ` x ) - ( D - E ) ) ) < k ) ) ) ) $=
    ( cr wf wa wcel cc0 cv clt wbr cmin co caddc cioo csn cdif cdm wss cabs cfv wi wral wrex cpw cof cvv reex a1i ssid jca gsspw syl simpl id simpr stdlib.limits.limit-difference ) IIBJZIICJZKZDILZKZEILZKZHILZKZMFNZOPZMGNZOPZDVNQRZDVNSRZTRZDUAZUBZBUCZUDZKZMANZDQRZUEUFZOPZWFVNOPZKZWDBUFZEQRZUEUFZVLOPZUGZAIUHZKZGIUIZUGZFIUHZKZVMVOVTCUCZUDZKZWIWDCUFZHQRZUEUFZVLOPZUGZAIUHZKZGIUIZUGZFIUHZKZIIUJZLZXPKZVCKZVDKZVFKZVHKZVJKZWSKZXMKVMVOVTBCQUKZRZUCUDKWIWDYEUFEHQRQRUEUFVLOPUGAIUHKGIUIUGFIUHXNYCXMXNYBWSXNYAVJXNXTVHXNXSVFXNXRVDXNXQVCXNXPXPXNIULLZIIUDZKZXPXNYFYGYFXNUMUNZYGXNIUOZUNZUPZIIULUQZURZYNUPXNWTVCWTXMUSZWTVKVCVKWSUSZVKVIVCVIVJUSZVIVGVCVGVHUSZVGVEVCVEVFUSZVEVCVCVCVDUSVCUTURURURURURURUPXNWTVDYOWTVKVDYPVKVIVDYQVIVGVDYRVGVEVDYSVCVDVAURURURURURUPXNWTVFYOWTVKVFYPVKVIVFYQVIVGVFYRVEVFVAURURURURUPXNWTVHYOWTVKVHYPVKVIVHYQVGVHVAURURURUPXNWTVJYOWTVKVJYPVIVJVAURURUPXNWTWSYOVKWSVAURUPWTXMVAUPAIIBCFGDEHVBUR $.
$}
