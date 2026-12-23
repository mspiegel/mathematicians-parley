$( proofs/hammack/powers-of-two-onto/powers-of-two-onto, elaborated from proofs/hammack/powers-of-two-onto.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  $d j k n p s x $.
  $d A j k n p s x $.
  proofs.hammack.powers-of-two-onto.powers-of-two-onto $p |- ( ( A : ZZ --> ran ( n e. ZZ |-> ( 2 ^ n ) ) /\ A. n e. ZZ ( A ` n ) = ( 2 ^ n ) ) -> A : ZZ -onto-> ran ( n e. ZZ |-> ( 2 ^ n ) ) ) $=
    ( cz c2 cv cexp co cmpt crn wf cfv wceq wral wa wfo vk vx wrex simpl id syl wcel vj vs simpr cvv wb ovex a1i ralrimiva oveq2d cbvmptv elrnmptg mpbid vp eqeq2d cbvrexvw bitr4i wi fveq2d eqeq12d rspcv mpd eqcomd eqtrd jca rspcev ex rexlimdva dffo3 mpbird ) CBCDBEZFGZHZIZAJZVLAKZVMLZBCMZNZCVOAOZVPPEZQEZAKZLZQCRZPVOMZNZVTVPWGVTVPVPVPVSSVPTUAVTWFPVOVTWBVOUBZNZWBDUCEZFGZLZUCCRZWFWJWBDUDEZFGZLZUDCRZWNWJWIWRVTWIUEWJWPUFUBZUDCMWIWRUGWJWSUDCWSWJWOCUBNDWOFUHUIUJUDCWPWBVNUFBUDCVMWPVLWOLZVLWODFWTTUKULUMUAUNWRWNUGWJWRWBDUOEZFGZLZUOCRWNWQXCUDUOCWOXALZWPXBWBXDWOXADFXDTUKUPUQWMXCUCUOCWKXALZWLXBWBXEWKXADFXETUKUPUQURUIUNWJWMWFUCCWJWKCUBZNZWMWFXGWMNZXFWBWKAKZLZNWFXHXFXJXHXGXFXGWMSZWJXFUEZUAZXHWBWLXIXGWMUEXHXIWLXHVSXIWLLZXHXGVSXKXGWJVSWJXFSWJVTVSVTWISVPVSUEUAUAUAXHXFVSXNUSXMVRXNBWKCVLWKLZVQXIVMWLXOVLWKAXOTZUTXOVLWKDFXPUKVAVBUAVCVDVEVFWEXJQWKCWCWKLZWDXIWBXQWCWKAXQTUTUPVGUAVHVIVCUJVFWAWHUGVTQPCVOAVJUIVK $.
$}
