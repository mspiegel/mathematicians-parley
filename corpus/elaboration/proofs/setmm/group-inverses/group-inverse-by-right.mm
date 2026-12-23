$( proofs/setmm/group-inverses/group-inverse-by-right, elaborated from proofs/setmm/group-inverses.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  proofs.setmm.group-inverses.group-inverse-by-right $p |- ( ( ( A e. Grp /\ B e. ( Base ` A ) ) /\ C e. ( Base ` A ) ) -> ( ( ( invg ` A ) ` B ) = C <-> ( B ( +g ` A ) C ) = ( 0g ` A ) ) ) $=
    ( cgrp wcel cbs cfv wa cminusg wceq cplusg co c0g simpl id syl simpr jca eqid grprinv oveq2d eqeq1d mpbid eqcomd eqtrd w3a wb grpinvcl 3jca grplcan impbida ) ADEZBAFGZEZHZCUMEZHZBAIGZGZCJZBCAKGZLZAMGZJZUQUTHZBUSVALZVCJZVDVEUQVGUQUTNUQUOVGUQULUNUQUOULUOUPNZUOULULULUNNZULOZPZPZUQUOUNVHULUNQZPZRZUMVAAURBVCUMSZVASZVCSZURSZTZPZPVEVFVBVCVEUSCBVAUQUTQUAUBUCUQVDHZVFVBJZUTWBVFVCVBWBUQVGUQVDNZWAPWBVBVCUQVDQUDUEWBULUSUMEZUPUNUFZHWCUTUGWBULWFWBUQULWDVLPWBWEUPUNWBUQWEWDUQUOWEVOUMAURBVPVSUHPPWBUQUPWDUOUPQPWBUQUNWDVNPUIRUMVAAUSCBVPVQUJPUCUK $.
$}
