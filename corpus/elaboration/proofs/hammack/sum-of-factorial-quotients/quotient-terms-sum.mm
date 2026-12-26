$( proofs/hammack/sum-of-factorial-quotients/quotient-terms-sum, elaborated from proofs/hammack/sum-of-factorial-quotients.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  $d c k m $.
  $d A c k m $.
  $d B c k m $.
  proofs.hammack.sum-of-factorial-quotients.quotient-terms-sum $p |- ( ( ( A e. NN /\ B : NN --> RR ) /\ A. k e. NN ( B ` k ) = ( k / ( ! ` ( k + 1 ) ) ) ) -> sum_ k e. ( 1 ... A ) ( B ` k ) = sum_ k e. ( 1 ... A ) ( k / ( ! ` ( k + 1 ) ) ) ) $=
    ( cn wcel cr wf wa cv cfv c1 caddc co cfa cdiv wceq wral cfz vc csu simpl simpr syl wi elfznn id fveq2d oveq1d oveq12d eqeq12d rspcv mpd ralrimiva r19.21bi sumeq2dv wb vm cbvsumv eqeq1i eqeq2i bitri bitr4i a1i mpbid ) ADEZDFBGZHZCIZBJZVHVHKLMZNJZOMZPZCDQZHZKARMZSIZBJZSTZVPVQVQKLMZNJZOMZSTZPZVPVICTZVPVLCTZPZVOVPVRWBSVOVRWBPZSVPVOWHSVPVOVQVPEZHZVNWHWJVOVNVOWIUAVGVNUBUCWJVQDEZVNWHUDWJWIWKVOWIUBVQAUEUCVMWHCVQDVHVQPZVIVRVLWBWLVHVQBWLUFZUGWLVHVQVKWAOWMWLVJVTNWLVHVQKLWMUHUGUIUJUKUCULUMUNUOWDWGUPVOWDVPUQIZBJZUQTZVPWNWNKLMZNJZOMZUQTZPZWGWDWPWCPXAVSWPWCVPVRWOSUQVQWNPZVQWNBXBUFZUGURUSWCWTWPVPWBWSSUQXBVQWNWAWROXCXBVTWQNXBVQWNKLXCUHUGUIURUTVAWGWPWFPXAWEWPWFVPVIWOCUQVHWNPZVHWNBXDUFZUGURUSWFWTWPVPVLWSCUQXDVHWNVKWROXEXDVJWQNXDVHWNKLXEUHUGUIURUTVAVBVCVD $.
$}
