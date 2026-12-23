$( proofs/hammack/subset-and-intersection/subset-iff-intersection, elaborated from proofs/hammack/subset-and-intersection.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/sets/subset-antisymmetric.mm $]

${
  $d j k m $.
  $d A j k m $.
  $d B j k m $.
  proofs.hammack.subset-and-intersection.subset-iff-intersection $p |- ( ( A e. _V /\ B e. _V ) -> ( A C_ B <-> ( A i^i B ) = A ) ) $=
    ( cvv wcel wa wss cin wceq simpl id syl inex1g jca vm cv wral simpr wb elin a1i mpbid simpld ralrimiva dfss3 mpbird vk ssel2 stdlib.sets.subset-antisymmetric vj eqcomd eleq2d simprd impbida ) ACDZBCDZEZABFZABGZAHZUPUQEZURCDZUNEZURAFZEZAURFZEUSUTVDVEUTVBVCUTVAUNUTUNVAUTUPUNUPUQIZUPUNUNUNUOIZUNJZKZKZABCLKVJMUTVCNOZADZNURPZUTVLNURUTVKURDZEZVLVKBDZVOVNVLVPEZUTVNQVNVQRVOVKABSTUAUBUCVCVMRUTNURAUDTUEMUTVEUFOZURDZUFAPZUTVSUFAUTVRADZEZVSWAVRBDZEZWBWAWCUTWAQZWBUQWAEWCWBUQWAWBUTUQUTWAIUPUQQKWEMABVRUGKMVSWDRWBVRABSTUEUCVEVTRUTUFAURUDTUEMURAUHKUPUSEZUQUIOZBDZUIAPZWFWHUIAWFWGADZEZWJWHWKWGURDZWJWHEZWKWJWLWFWJQWKAURWGWKURAWKWFUSWFWJIUPUSQKUJUKUAWLWMRWKWGABSTUAULUCUQWIRWFUIABUDTUEUM $.
$}
