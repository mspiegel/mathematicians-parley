$( tests/elaborator/a-sum-dividing-by-a-positive-index/a-sum-dividing-by-a-positive-index, elaborated from tests/elaborator/a-sum-dividing-by-a-positive-index.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  $d c k m u $.
  $d A c k m u $.
  tests.elaborator.a-sum-dividing-by-a-positive-index.a-sum-dividing-by-a-positive-index $p |- ( ( A e. NN /\ A. k e. ( 1 ... A ) 0 <_ ( 1 / k ) ) -> sum_ k e. ( 1 ... A ) 0 <_ sum_ k e. ( 1 ... A ) ( 1 / k ) ) $=
    ( cn wcel cc0 c1 cv cdiv co cle wbr cfz wral wa vc csu cfn fzfi a1i cr vu 0re ralrimiva wb vm wceq biid cbvralvw bitr4i mpbid r19.21bi 1re simpr elfznn syl nnre nnne0d redivcld id oveq2d eleq1d breq2d fsumle eqid cbvsumv breq1i breq2i bitri ) ACDZEFBGZHIZJKZBFALIZMZNZVMEOPZVMFOGZHIZOPZJKZVMEBPZVMVKBPZJKZVOVMEVROVMQDVOFARSVOETDZOVMVOWDUAVMMZWDOVMMZVOWDUAVMWDVOUAGZVMDZNZUBSUCWEWFUDVOWEWDUEVMMWFWDWDUAUEVMWDWDUDZWGUEGZUFZWDUGZSUHWDWDOUEVMWJVQWKUFZWMSUHUISUJUKVOVRTDZOVMVOFWGHIZTDZUAVMMZWOOVMMZVOWQUAVMWIFWGFTDWIULSWIWGCDZWGTDWIWHWTVOWHUMZWGAUNZUOZWGUPUOWIWGXCUQURUCWRWSUDVOWRFWKHIZTDZUEVMMWSWQXEUAUEVMWLWPXDTWLWGWKFHWLUSUTVAUHWOXEOUEVMWNVRXDTWNVQWKFHWNUSZUTZVAUHUISUJUKVOEVRJKZOVMVOVNXHOVMMZVIVNUMVNXIUDVOVNEXDJKZUEVMMXIVLXJBUEVMVJWKUFZVKXDEJXKVJWKFHXKUSZUTZVBUHXHXJOUEVMWNVRXDEJXGVBUHUISUJUKVCVTWCUDVOVTVMEUEPZVMXDUEPZJKZWCVTXNVSJKXPVPXNVSJVMEEOUEEEUFZWNEVDZSVEVFVSXOXNJVMVRXDOUEXGVEVGVHWCXNWBJKXPWAXNWBJVMEEBUEXQXKXRSVEVFWBXOXNJVMVKXDBUEXMVEVGVHUISUJ $.
$}
