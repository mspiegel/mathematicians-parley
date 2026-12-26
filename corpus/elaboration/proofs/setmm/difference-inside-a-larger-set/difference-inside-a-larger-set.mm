$( proofs/setmm/difference-inside-a-larger-set/difference-inside-a-larger-set, elaborated from proofs/setmm/difference-inside-a-larger-set.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/sets/subset-antisymmetric.mm $]

${
  $d k m $.
  $d A k m $.
  $d B k m $.
  $d C k m $.
  proofs.setmm.difference-inside-a-larger-set.difference-inside-a-larger-set $p |- ( ( ( ( A e. _V /\ B e. _V ) /\ C e. _V ) /\ A C_ C ) -> ( A \ B ) = ( ( C \ B ) i^i A ) ) $=
    ( cvv wcel wa wss cdif cin wceq simpl id syl difexg simpr inex1g jca vm cv wral wn wb eldif a1i mpbid ssel2 mpbird elin ralrimiva dfss3 vk stdlib.sets.subset-antisymmetric ) ADEZBDEZFZCDEZFZACGZFZABHZDEZCBHZAIZDEZFZUTVCGZFZVCUTGZFUTVCJUSVGVHUSVEVFUSVAVDUSUMVAUSUQUMUQURKZUQUOUMUOUPKUOUMUMUMUNKUMLMMMABDNMUSVBDEZVDUSUPVJUSUQUPVIUOUPOMCBDNMVBADPMQUSVFRSZVCEZRUTTZUSVLRUTUSVKUTEZFZVLVKVBEZVKAEZFZVOVPVQVOVPVKCEZVKBEZUAZFZVOVSWAVOURVQFVSVOURVQVOUSURUSVNKUQUROMVOVQWAFZVQVOVNWCUSVNOZVNWCUBZVOVKABUCZUDZUEZVQWAKZMZQACVKUFMVOWCWAWHVQWAOMQVPWBUBVOVKCBUCUDUGWJQVLVRUBVOVKVBAUHUDUGUIVFVMUBUSRUTVCUJUDUGQUSVHUKSZUTEZUKVCTZUSWLUKVCUSWKVCEZFZWLWKAEZWKBEZUAZFZWOWPWRWOWKVBEZWPFZWPWOWNXAUSWNOZWNXAUBZWOWKVBAUHZUDZUEZWTWPOMWOWKCEZWRFZWRWOWTXHWOXAWTXFWTWPKMWTXHUBWOWKCBUCUDUEXGWROMQWLWSUBWOWKABUCUDUGUIVHWMUBUSUKVCUTUJUDUGQUTVCULM $.
$}
