$( proofs/setmm/difference-laws/intersection-with-difference, elaborated from proofs/setmm/difference-laws.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/sets/subset-antisymmetric.mm $]

${
  $d k m $.
  $d A k m $.
  $d B k m $.
  proofs.setmm.difference-laws.intersection-with-difference $p |- ( ( A e. _V /\ B e. _V ) -> ( A i^i ( A \ B ) ) = ( A \ B ) ) $=
    ( cvv wcel wa cdif cin wss wceq simpl id syl inex1g difexg jca vm cv wral simpr wb elin a1i mpbid simprd ralrimiva dfss3 mpbird vk wn eldif simpld stdlib.sets.subset-antisymmetric ) ACDZBCDZEZAABFZGZCDZUPCDZEZUQUPHZEZUPUQHZEUQUPIUOVBVCUOUTVAUOURUSUOUMURUOUMUMUMUNJZUMKZLZAUPCMLUOUMUSVFABCNLOUOVAPQZUPDZPUQRZUOVHPUQUOVGUQDZEZVGADZVHVKVJVLVHEZUOVJSVJVMTVKVGAUPUAUBUCUDUEVAVITUOPUQUPUFUBUGOUOVCUHQZUQDZUHUPRZUOVOUHUPUOVNUPDZEZVOVNADZVQEZVRVSVQVRVTVSVRVSVQVRVSVNBDZUIZVRVQVSWBEZUOVQSZVQWCTZVRVNABUJZUBZUCZUKZWDOZVSVQJLVRVTVQWJVSVQSLOVOVTTVRVNAUPUAUBUGUEVCVPTUOUHUPUQUFUBUGOUQUPULL $.
$}
