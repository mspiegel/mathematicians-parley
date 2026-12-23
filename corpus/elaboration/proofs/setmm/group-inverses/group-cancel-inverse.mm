$( proofs/setmm/group-inverses/group-cancel-inverse, elaborated from proofs/setmm/group-inverses.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ proofs/setmm/group-inverses/group-left-identity.mm $]

${
  proofs.setmm.group-inverses.group-cancel-inverse $p |- ( ( ( A e. Grp /\ B e. ( Base ` A ) ) /\ C e. ( Base ` A ) ) -> ( B ( +g ` A ) ( ( ( invg ` A ) ` B ) ( +g ` A ) C ) ) = C ) $=
    ( cgrp wcel cbs cfv wa cminusg cplusg co c0g w3a wceq simpl id syl simpr jca eqid grpinvcl 3jca grpass eqcomd grprinv oveq1d eqtrd proofs.setmm.group-inverses.group-left-identity ) ADEZBAFGZEZHZCUJEZHZBBAIGZGZCAJGZKZUQKZALGZCUQKZCUNUSBUPUQKZCUQKZVAUNVCUSUNUIUKUPUJEZUMMZHVCUSNUNUIVEUNULUIULUMOZULUIUIUIUKOZUIPZQZQZUNUKVDUMUNULUKVFUIUKRZQZUNULVDUNUIUKVJVLSZUJAUOBUJTZUOTZUAQULUMRZUBSUJUQABUPCVNUQTZUCQUDUNVBUTCUQUNULVBUTNVMUJUQAUOBUTVNVQUTTVOUEQUFUGUNUIUMHVACNUNUIUMVJVPSACUHQUG $.
$}
