$( proofs/setmm/group-inverses/group-inverse-of-inverse, elaborated from proofs/setmm/group-inverses.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ proofs/setmm/group-inverses/group-left-inverse.mm $]

${
  proofs.setmm.group-inverses.group-inverse-of-inverse $p |- ( ( A e. Grp /\ B e. ( Base ` A ) ) -> ( ( invg ` A ) ` ( ( invg ` A ) ` B ) ) = B ) $=
    ( cgrp wcel cbs cfv wa cminusg cplusg co wceq c0g simpl id syl simpr jca eqid grpinvcl grprinv proofs.setmm.group-inverses.group-left-inverse eqcomd eqtrd w3a wb 3jca grplcan mpbid ) ACDZBAEFZDZGZBAHFZFZUNUMFZAIFZJZUNBUPJZKZUOBKZULUQALFZURULUIUNUJDZGZUQVAKULUIVBULUIUIUIUKMZUINZOZULULVBULUIUKVFUIUKPZQZUJAUMBUJRZUMRZSZOZQZUJUPAUMUNVAVIUPRZVARVJTOULURVAULULURVAKVHABUAOUBUCULUIUOUJDZUKVBUDZGUSUTUEULUIVPVFULVOUKVBULVCVOVMUJAUMUNVIVJSOVGVLUFQUJUPAUOBUNVIVNUGOUH $.
$}
