$( tests/elaborator/a-let-membership-carried-by-a-subset/a-let-membership-carried-by-a-subset, elaborated from tests/elaborator/a-let-membership-carried-by-a-subset.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/definitions.mm $]

${
  tests.elaborator.a-let-membership-carried-by-a-subset.a-let-membership-carried-by-a-subset $p |- ( ( ( A e. Grp /\ B e. ( SubGrp ` A ) ) /\ C e. B ) -> ( C ( +g ` A ) ( ( invg ` A ) ` C ) ) = ( 0g ` A ) ) $=
    ( cgrp wcel csubg cfv wa cbs cminusg cplusg co c0g wceq simpl id syl wss simpr eqid subgss sseldd jca grprinv ) ADEZBAFGZEZHZCBEZHZUECAIGZEZHCCAJGZGAKGZLAMGZNUJUEULUJUHUEUHUIOZUHUEUEUEUGOUEPQQUJBUKCUJUGBUKRUJUHUGUPUEUGSQUKBAUKTZUAQUHUISUBUCUKUNAUMCUOUQUNTUOTUMTUDQ $.
$}
