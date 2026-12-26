$( proofs/setmm/set-order-laws/union-equals-intersection, elaborated from proofs/setmm/set-order-laws.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/proved.mm $]
$[ proofs/setmm/subset-of-union/subset-of-union.mm $]
$[ proofs/setmm/intersection-subsets/intersection-subset-right.mm $]
$[ proofs/setmm/subset-of-union-right/subset-of-union-right.mm $]
$[ proofs/setmm/intersection-subsets/intersection-subset-left.mm $]
$[ stdlib/sets/subset-antisymmetric.mm $]

${
  proofs.setmm.set-order-laws.union-equals-intersection $p |- ( ( A e. _V /\ B e. _V ) -> ( ( A u. B ) = ( A i^i B ) <-> A = B ) ) $=
    ( cvv wcel wa cun cin wceq wss simpl id syl simpr jca cpw unexg proofs.setmm.subset-of-union.subset-of-union gsspw pweqd eleq2d mpbid elpwi proofs.setmm.intersection-subsets.intersection-subset-right sstr proofs.setmm.subset-of-union-right.subset-of-union-right proofs.setmm.intersection-subsets.intersection-subset-left stdlib.sets.subset-antisymmetric eqcomd uneq2d unidm a1i eqtrd inidm ineq2d impbida ) ACDZBCDZEZABFZABGZHZABHZURVAEZURABIZEZBAIZEVBVCVEVFVCURVDVCUPUQVCURUPURVAJZURUPUPUPUQJZUPKZLZLZVCURUQVGUPUQMZLZNZVCAUTIZUTBIZEVDVCVOVPVCAUTOZDZVOVCAUSOZDZVRVCUSCDZAUSIZEVTVCWAWBVCURWAVNABCCPZLZVCURWBVNABQLNAUSCRLVCVSVQAVCUSUTURVAMZSZTUAAUTUBLVCURVPVNABUCLNAUTBUDLNVCBUTIZUTAIZEVFVCWGWHVCBVQDZWGVCBVSDZWIVCWABUSIZEWJVCWAWKWDVCUQUPEWKVCUQUPVMVKNBAUELNBUSCRLVCVSVQBWFTUABUTUBLVCURWHVNABUFLNBUTAUDLNABUGLURVBEZUSAAGZUTWLUSAWMWLUSAAFZAWLBAAWLABURVBMZUHUIWNAHWLAUJUKULWLWMAWMAHWLAUMUKUHULWLABAWOUNULUO $.
$}
