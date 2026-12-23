$( proofs/setmm/group-inverses/group-left-identity, elaborated from proofs/setmm/group-inverses.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ proofs/setmm/group-inverses/group-left-inverse.mm $]

${
  proofs.setmm.group-inverses.group-left-identity $p |- ( ( A e. Grp /\ B e. ( Base ` A ) ) -> ( ( 0g ` A ) ( +g ` A ) B ) = B ) $=
    ( cgrp wcel cbs cfv wa c0g cplusg co cminusg wceq simpl id syl simpr jca eqid grprinv eqcomd oveq1d w3a grpinvcl 3jca grpass eqtrd proofs.setmm.group-inverses.group-left-inverse oveq2d grprid ) ACDZBAEFZDZGZAHFZBAIFZJZBUNUOJZBUMUPBBAKFZFZBUOJZUOJZUQUMUPBUSUOJZBUOJZVAUMUNVBBUOUMVBUNUMUMVBUNLUMUJULUMUJUJUJULMZUJNZOZUJULPZQZUKUOAURBUNUKRZUORZUNRZURRZSOTUAUMUJULUSUKDZULUBZGVCVALUMUJVNVFUMULVMULVGUMUMVMVHUKAURBVIVLUCOVGUDQUKUOABUSBVIVJUEOUFUMUTUNBUOUMUMUTUNLVHABUGOUHUFUMUMUQBLVHUKUOABUNVIVJVKUIOUF $.
$}
