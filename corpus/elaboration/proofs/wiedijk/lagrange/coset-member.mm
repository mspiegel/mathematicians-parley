$( proofs/wiedijk/lagrange/coset-member, elaborated from proofs/wiedijk/lagrange.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/proved.mm $]

${
  $d A m $.
  $d B m $.
  $d C m $.
  proofs.wiedijk.lagrange.coset-member $p |- ( ( ( A e. Grp /\ B e. ( SubGrp ` A ) ) /\ C e. ( Base ` A ) ) -> C e. ( { C } ( LSSum ` A ) B ) ) $=
    ( cgrp wcel csubg cfv wa cbs csn clsm co vm cv cplusg wceq wrex c0g simpl simpr syl eqid subg0cl id jca grprid eqcomd oveq2d eqeq2d rspcev wss w3a wb subgss 3jca gelcoset mpbird ) ADEZBAFGZEZHZCAIGZEZHZCCJZBAKGZLZEZCCMNZAOGZLZPZMBQZVDARGZBEZCCVNVJLZPZHVMVDVOVQVDUTVOVDVAUTVAVCSZURUTTZUAZBAVNVNUBZUCUAVDVPCVDURVCHVPCPVDURVCVDVAURVRVAURURURUTSZURUDZUAZUAZVAVCTZUEVBVJACVNVBUBZVJUBWAUFUAUGUEVLVQMVNBVIVNPZVKVPCWHVIVNCVJWHUDUHUIUJUAVDURBVBUKZVCULVHVMUMVDURWIVCWEVDUTWIVTVBBAWGUNUAWFUOMCBACUPUAUQ $.
$}
