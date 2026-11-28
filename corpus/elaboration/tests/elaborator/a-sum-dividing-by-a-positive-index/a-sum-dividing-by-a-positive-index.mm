$( tests/elaborator/a-sum-dividing-by-a-positive-index/a-sum-dividing-by-a-positive-index, elaborated from tests/elaborator/a-sum-dividing-by-a-positive-index.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/definitions.mm $]

${
  $d c k m u $.
  $d A c k m u $.
  tests.elaborator.a-sum-dividing-by-a-positive-index.a-sum-dividing-by-a-positive-index $p |- ( ( A e. NN /\ A. k e. ( 1 ... A ) 0 <_ ( 1 / k ) ) -> sum_ k e. ( 1 ... A ) 0 <_ sum_ k e. ( 1 ... A ) ( 1 / k ) ) $=
    ( cn wcel cc0 c1 cv cdiv co cle wbr cfz wral wa vc csu cfn fzfi a1i cr vu 0re ralrimiva wb wceq biid cbvralvw mpbid r19.21bi 1re simpr elfznn syl nnre nnne0d redivcld id oveq2d eleq1d vm breq2d bitri fsumle eqid cbvsumv breq1i breq2i ) ACDZEFBGZHIZJKZBFALIZMZNZVLEOPZVLFOGZHIZOPZJKZVLEBPZVLVJBPZJKZVNVLEVQOVLQDVNFARSVNETDZOVLVNWCUAVLMZWCOVLMZVNWCUAVLWCVNUAGZVLDZNZUBSUCWDWEUDVNWCWCUAOVLWCWCUDWFVPUEZWCUFSUGSUHUIVNVQTDZOVLVNFWFHIZTDZUAVLMZWJOVLMZVNWLUAVLWHFWFFTDWHUJSWHWFCDZWFTDWHWGWOVNWGUKZWFAULZUMZWFUNUMWHWFWRUOUPUCWMWNUDVNWLWJUAOVLWIWKVQTWIWFVPFHWIUQURUSUGSUHUIVNEVQJKZOVLVNVMWSOVLMZVHVMUKVMWTUDVNVMEFUTGZHIZJKZUTVLMWTVKXCBUTVLVIXAUEZVJXBEJXDVIXAFHXDUQURVAUGXCWSUTOVLXAVPUEZXBVQEJXEXAVPFHXEUQURVAUGVBSUHUIVCVSWBUDVNVSVLEUTPZVLXBUTPZJKZWBVSXFVRJKXHVOXFVRJVLEEOUTEEUEZVPXAUEZEVDZSVEVFVRXGXFJVLVQXBOUTXJVPXAFHXJUQURVEVGVBXHVTXGJKWBXFVTXGJVLEEUTBXIXAVIUEZXKSVEVFXGWAVTJVLXBVJUTBXLXAVIFHXLUQURVEVGVBVBSUH $.
$}
