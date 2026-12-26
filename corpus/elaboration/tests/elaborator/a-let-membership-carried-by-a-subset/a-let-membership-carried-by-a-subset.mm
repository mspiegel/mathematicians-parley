$( tests/elaborator/a-let-membership-carried-by-a-subset/a-let-membership-carried-by-a-subset, elaborated from tests/elaborator/a-let-membership-carried-by-a-subset.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.elaborator.a-let-membership-carried-by-a-subset.a-let-membership-carried-by-a-subset $p |- ( ( ( A e. Grp /\ B e. ( SubGrp ` A ) ) /\ C e. B ) -> ( C ( +g ` A ) ( ( invg ` A ) ` C ) ) = ( 0g ` A ) ) $=
    ( cgrp wcel csubg cfv wa cbs cminusg cplusg co c0g wceq simpl id syl wss simpr eqid subgss sseldd jca grprinv ) ADEZBAFGZEZHZCBEZHZUECAIGZEZHCCAJGZGAKGZLAMGZNUJUEULUJUHUEUHUIOZUHUEUEUEUGOUEPQQUJBUKCUJUGBUKRUJUHUGUPUEUGSQUKBAUKTZUAQUHUISUBUCUKUNAUMCUOUQUNTUOTUMTUDQ $.
$}
