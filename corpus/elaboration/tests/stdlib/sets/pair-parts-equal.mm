$( tests/stdlib/sets/pair-parts-equal, elaborated from tests/stdlib/sets.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.stdlib.sets.pair-parts-equal $p |- ( ( ( ( ( A e. RR /\ B e. RR ) /\ C e. RR ) /\ D e. RR ) /\ <. A , B >. = <. C , D >. ) -> ( A = C /\ B = D ) ) $=
    ( cr wcel wa cop wceq simpr cvv wb simpl id syl elex jca opthg mpbid simpld simprd ) AEFZBEFZGZCEFZGZDEFZGZABHZCDHZIZGZACIZBDIZULUMUNULUKUMUNGZUHUKJZULAKFZBKFZGZUKUOLZULUQURULUBUQULUHUBUHUKMZUHUFUBUFUGMZUFUDUBUDUEMZUDUBUBUBUCMZUBNZOZOZOZOZAEPZOZULUCURULUHUCVAUHUFUCVBUFUDUCVCUBUCJZOZOZOZBEPZOZQZABCDKKRZOZSZTULUMUNWAUAQ $.
$}
