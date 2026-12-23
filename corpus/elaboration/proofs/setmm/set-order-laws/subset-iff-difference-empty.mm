$( proofs/setmm/set-order-laws/subset-iff-difference-empty, elaborated from proofs/setmm/set-order-laws.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/proved.mm $]
$[ proofs/setmm/subset-of-union-right/subset-of-union-right.mm $]

${
  proofs.setmm.set-order-laws.subset-iff-difference-empty $p |- ( ( A e. _V /\ B e. _V ) -> ( A C_ B <-> ( A \ B ) = (/) ) ) $=
    ( cvv wcel wa wss cdif c0 wceq simpr ssdif syl difid a1i sseq2d mpbid ss0b sylib cpw cun simpl id jca unexg proofs.setmm.subset-of-union-right.subset-of-union-right gsspw un0 eqcomd undif2 uneq2d eqeq1d eqtrd pweqd eleq2d elpwi impbida ) ACDZBCDZEZABFZABGZHIZUSUTEZVAHFZVBVCVABBGZFZVDVCUTVFUSUTJABBKLVCVEHVAVEHIVCBMNOPVAQRUSVBEZABSZDZUTVGABATZSZDZVIVGVJCDZAVJFZEVLVGVMVNVGURUQEVMVGURUQVGUSURUSVBUAZUQURJZLZVGUSUQVOUSUQUQUQURUAZUQUBZLZLZUCBACCUDLVGUSVNVGUQURWAVQUCABUELUCAVJCUFLVGVKVHAVGVJBVGBVJVGBBHTZVJVGWBBWBBIVGBUGNUHVGBVATZVJIZWBVJIWDVGBAUINVGWCWBVJVGVAHBUSVBJUJUKPULUHUMUNPABUOLUP $.
$}
