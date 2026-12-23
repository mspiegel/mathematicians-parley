$( proofs/setmm/image-is-codomain/image-is-codomain, elaborated from proofs/setmm/image-is-codomain.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/proved.mm $]
$[ stdlib/sets/subset-antisymmetric.mm $]

${
  $d k m x y $.
  $d A k m x y $.
  $d B k m x y $.
  $d C k m x y $.
  proofs.setmm.image-is-codomain.image-is-codomain $p |- ( ( ( ( A e. _V /\ B e. _V ) /\ C : A --> B ) /\ A. y e. B E. x e. A y = ( C ` x ) ) -> ( C " A ) = B ) $=
    ( cvv wcel wa wf cv cfv wceq wrex wral cima wss simpl simpr syl id fex syl2anc imaexg jca fimass vm vk wi eqeq1d rexbidva rspcv mpd wb fveq2d eqeq2d cbvrexvw a1i mpbid w3a ssid 3jca gfnfvima eqcomd eleq1d ex rexlimdva ralrimiva dfss3 mpbird stdlib.sets.subset-antisymmetric ) CFGZDFGZHZCDEIZHZBJZAJZEKZLZACMZBDNZHZECOZFGZVLHZWCDPZHZDWCPZHWCDLWBWGWHWBWEWFWBWDVLWBEFGZWDWBVNVKWIWBVOVNVOWAQZVMVNRZSZWBVOVKWJVOVMVKVMVNQZVMVKVKVKVLQVKTSSSCDFEUAUBECFUCSWBVOVLWJVOVMVLWMVKVLRSSUDWBVNWFWLCDECUESUDWBWHUFJZWCGZUFDNZWBWOUFDWBWNDGZHZWNUGJZEKZLZUGCMZWOWRWNVRLZACMZXBWRWAXDWRWAXDHWAWRWAXDWRWBWAWBWQQZVOWARZSZWRWAXDXGWRWQWAXDUHZWBWQRZVTXDBWNDVPWNLZVSXCACXJVQCGZHZVPWNVRXLXJXJXJXKQZXJTZSZUIZUJZUKZSZULUDWAXDQSXSULXDXBUMWRXCXAAUGCVQWSLZVRWTWNXTVQWSEXTTUNUOUPUQURWRXAWOUGCWRWSCGZHZXAWOYBXAHZWTWCGZWOYCVNCCPZYAUSYDYCVNYEYAYCYBVNYBXAQZYBWRVNWRYAQWRWBVNXEWLSSSYEYCCUTUQYCYBYAYFWRYARSVACDWSCEVBSYCWTWNWCYCWNWTYBXARVCVDURVEVFULVGWHWPUMWBUFDWCVHUQVIUDWCDVJS $.
$}
