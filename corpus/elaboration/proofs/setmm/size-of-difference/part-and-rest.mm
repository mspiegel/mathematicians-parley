$( proofs/setmm/size-of-difference/part-and-rest, elaborated from proofs/setmm/size-of-difference.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/sets/subset-antisymmetric.mm $]

${
  $d A m $.
  $d B m $.
  proofs.setmm.size-of-difference.part-and-rest $p |- ( ( ( A e. _V /\ B e. _V ) /\ B C_ A ) -> ( B u. ( A \ B ) ) = A ) $=
    ( cvv wcel wa wss cdif cun wceq simpl simpr syl id difexg jca unexg difss a1i unss sylib vm cv wral wn elun1 wb eldif mpbird elun2 wo exmid mpjaodan ralrimiva dfss3 stdlib.sets.subset-antisymmetric ) ACDZBCDZEZBAFZEZBABGZHZCDZUPEZVBAFZEZAVBFZEVBAIUTVFVGUTVDVEUTVCUPUTUQVACDZEVCUTUQVHUTURUQURUSJZUPUQKLUTUPVHUTURUPVIURUPUPUPUQJZUPMZLZLZABCNLOBVACCPLVMOUTUSVAAFZEVEUTUSVNURUSKVNUTABQROBVAASTOUTVGUAUBZVBDZUAAUCZUTVPUAAUTVOADZEZVOBDZVPVTUDZVSVTEVTVPVSVTKVOBVAUELVSWAEZVOVADZVPWBWCVRWAEZWBVRWAWBVSVRVSWAJUTVRKLVSWAKOWCWDUFWBVOABUGRUHVOVABUILVTWAUJVSVTUKRULUMVGVQUFUTUAAVBUNRUHOVBAUOL $.
$}
