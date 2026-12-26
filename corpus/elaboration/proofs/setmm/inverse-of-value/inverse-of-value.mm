$( proofs/setmm/inverse-of-value/inverse-of-value, elaborated from proofs/setmm/inverse-of-value.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/proved.mm $]

${
  proofs.setmm.inverse-of-value.inverse-of-value $p |- ( ( ( ( ( A e. _V /\ B e. _V ) /\ ( C : A --> B /\ C : A -1-1-> B ) ) /\ ( C " A ) = B ) /\ D e. A ) -> ( `' C ` ( C ` D ) ) = D ) $=
    ( cvv wcel wa wf wf1 cima wceq cfv ccnv simpl simpr syl jca gf1cnvfv1 ) AEFZBEFZGZABCHZABCIZGZGZCAJZBKZGZDAFZGZUCUIGDCLCMLDKUJUCUIUJUDUCUJUHUDUHUINUHUEUDUEUGNUAUDOPPUBUCOPUHUIOQABDCRP $.
$}
